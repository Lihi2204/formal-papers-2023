module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George A. Elliott, Qingzhai Fan, Xiaochun
   Fang, "Non unital generalized tracially approximated C*-algebras", arXiv:2310.12548,
   https://arxiv.org/abs/2310.12548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
public import Papers.arxiv_2310_12548.CuntzCalculus
public import Papers.arxiv_2310_12548.Defs
public import Papers.arxiv_2310_12548.MatrixStabilization
public import Papers.arxiv_2310_12548.SimpleCuntzStructure
public import Papers.arxiv_2310_12548.WeakDivisibilityHelpers
public import Papers.arxiv_2310_12548.WeakDivisibilitySplit

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Matrix Block Permutations and Two-Stage Splitting Combination for Theorem 3.4

Provides matrix block-diagonal / repetition Cuntz equivalence lemmas and the unified
two-stage splitting combiner `combineWeakDivisibilitySplit` used across all cases of
**Theorem 3.4** from Section 3 of George A. Elliott, Qingzhai Fan, and
Xiaochun Fang, *Non unital generalized tracially approximated $C^*$-algebras*
(`arXiv:2310.12548`).

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - Proof of `\label{thm:3.4}`, combination of first and second $\mathrm{gTA}\Omega$ splittings.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open WithCStarModule
open scoped CStarAlgebra ComplexOrder Matrix NNReal

namespace Papers.arxiv_2310_12548

universe u

section MatrixSubalgebraAndBlocks

variable {E : Type*} [NonUnitalCStarAlgebra E] [PartialOrder E] [StarOrderedRing E]

omit [PartialOrder E] [StarOrderedRing E] in
lemma mapMatrixSubalgebraHom_padToMatrix (B : NonUnitalStarSubalgebra ℂ E)
    {n N : ℕ} (M : CStarMatrix (Fin n) (Fin n) B) :
    mapMatrixSubalgebraHom B N (padToMatrix N M) =
      padToMatrix N (mapMatrixSubalgebraHom B n M) := by
  ext i j
  simp only [mapMatrixSubalgebraHom_apply, padToMatrix_apply]
  split_ifs <;> rfl

omit [PartialOrder E] [StarOrderedRing E] in
lemma mapMatrixSubalgebraHom_repeatBlockMatrix (B : NonUnitalStarSubalgebra ℂ E)
    (k : ℕ) {n : ℕ} (M : CStarMatrix (Fin n) (Fin n) B) :
    mapMatrixSubalgebraHom B (k * n) (repeatBlockMatrix k M) =
      repeatBlockMatrix k (mapMatrixSubalgebraHom B n M) := by
  ext i j
  simp only [mapMatrixSubalgebraHom_apply, repeatBlockMatrix_apply]
  split_ifs <;> rfl

omit [PartialOrder E] [StarOrderedRing E] in
lemma mapMatrixSubalgebraHom_blockDiagMatrix (B : NonUnitalStarSubalgebra ℂ E)
    {n m : ℕ} (M₁ : CStarMatrix (Fin n) (Fin n) B) (M₂ : CStarMatrix (Fin m) (Fin m) B) :
    mapMatrixSubalgebraHom B (n + m) (blockDiagMatrix M₁ M₂) =
      blockDiagMatrix (mapMatrixSubalgebraHom B n M₁) (mapMatrixSubalgebraHom B m M₂) := by
  ext i j
  simp only [mapMatrixSubalgebraHom_apply, blockDiagMatrix_apply]
  split_ifs <;> rfl

lemma mapMatrixSubalgebraHom_ofOne (B : NonUnitalStarSubalgebra ℂ E) [IsClosed (B : Set E)]
    {x : B} (hx : 0 ≤ x) :
    mapMatrixSubalgebraHom B 1 (StabilizedPos.ofOne hx).mat =
      (StabilizedPos.ofOne (a := (x : E)) hx).mat := by
  ext p q
  rfl

lemma mapMatrixSubalgebraHom_padToMatrix_ofOne (B : NonUnitalStarSubalgebra ℂ E)
    [IsClosed (B : Set E)] {N : ℕ} {x : B} (hx : 0 ≤ x) :
    mapMatrixSubalgebraHom B N (padToMatrix N (StabilizedPos.ofOne hx).mat) =
      padToMatrix N (StabilizedPos.ofOne (a := (x : E)) hx).mat := by
  ext i j
  rw [mapMatrixSubalgebraHom_apply, padToMatrix_apply, padToMatrix_apply]
  by_cases hi : i.1 < 1 <;> by_cases hj : j.1 < 1 <;> simp [hi, hj, StabilizedPos.ofOne_mat_apply]

lemma blockDiagMatrix_le_blockDiagMatrix {p q : ℕ}
    {X₁ X₂ : CStarMatrix (Fin p) (Fin p) E} {Y₁ Y₂ : CStarMatrix (Fin q) (Fin q) E}
    (hX : X₁ ≤ X₂) (hY : Y₁ ≤ Y₂) :
    blockDiagMatrix X₁ Y₁ ≤ blockDiagMatrix X₂ Y₂ := by
  rw [← sub_nonneg]
  have hsub : blockDiagMatrix X₂ Y₂ - blockDiagMatrix X₁ Y₁ =
      blockDiagMatrix (X₂ - X₁) (Y₂ - Y₁) := by
    ext i j
    simp only [CStarMatrix.sub_apply, blockDiagMatrix_apply]
    split_ifs <;> simp
  rw [hsub]
  exact blockDiagMatrix_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY)

private def padToMatrixHom {n N : ℕ} (hnN : n ≤ N) :
    CStarMatrix (Fin n) (Fin n) E →⋆ₙₐ[ℂ] CStarMatrix (Fin N) (Fin N) E where
  toFun := padToMatrix N
  map_mul' a b := padToMatrix_mul hnN a b
  map_add' a b := by
    ext i j; simp only [CStarMatrix.add_apply, padToMatrix_apply]; split_ifs <;> simp
  map_zero' := by ext i j; simp [padToMatrix_apply]
  map_smul' z a := by
    ext i j; simp only [CStarMatrix.smul_apply, padToMatrix_apply]; split_ifs <;> simp
  map_star' a := padToMatrix_star a

lemma padToMatrix_cutDown {n N : ℕ} (hnN : n ≤ N) {s : ℝ} (hs : 0 ≤ s)
    (x : CStarMatrix (Fin n) (Fin n) E) (hx : IsSelfAdjoint x) :
    CStarAlgebra.cutDown s (padToMatrix N x) = padToMatrix N (CStarAlgebra.cutDown s x) := by
  rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
  have hpx : IsSelfAdjoint (padToMatrix N x) := by
    rw [IsSelfAdjoint, ← padToMatrix_star, hx.star_eq]
  have hcont : Continuous (padToMatrixHom (E := E) hnN) :=
    AddMonoidHomClass.continuous_of_bound (padToMatrixHom (E := E) hnN) 1 fun a ↦ by
      rw [one_mul]; exact padToMatrix_norm_le hnN a
  exact ((padToMatrixHom hnN).map_cfcₙ (CStarAlgebra.cutFun s) x
    (CStarAlgebra.continuous_cutFun s).continuousOn
    (CStarAlgebra.cutFun_zero_of_nonneg hs) hcont hx hpx).symm

lemma repeatBlockMatrix_blockDiagMatrix_cuntzEquiv (r p q : ℕ)
    {X : CStarMatrix (Fin p) (Fin p) E} {Y : CStarMatrix (Fin q) (Fin q) E}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    CStarAlgebra.CuntzEquiv
      (repeatBlockMatrix r (blockDiagMatrix X Y))
      (reindexMatrix (finCongr (Nat.mul_add r p q))
        (blockDiagMatrix (repeatBlockMatrix r X) (repeatBlockMatrix r Y))) := by
  let σ : Fin (r * (p + q)) ≃ Fin (r * p + r * q) :=
    finProdFinEquiv.symm.trans <|
      ((Equiv.refl (Fin r)).prodCongr finSumFinEquiv.symm).trans <|
      (Equiv.prodSumDistrib (Fin r) (Fin p) (Fin q)).trans <|
      (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let σ' : Fin (r * (p + q)) ≃ Fin (r * (p + q)) :=
    σ.trans (finCongr (Nat.mul_add r p q).symm)
  have hentry : ∀ i j : Fin (r * (p + q)),
      reindexMatrix (finCongr (Nat.mul_add r p q))
        (blockDiagMatrix (repeatBlockMatrix r X) (repeatBlockMatrix r Y)) (σ' i) (σ' j) =
        repeatBlockMatrix r (blockDiagMatrix X Y) i j := by
    intro i j
    rcases Nat.eq_zero_or_pos r with rfl | _
    · exact absurd i.2 (by simp)
    · rcases hi : finProdFinEquiv.symm i with ⟨ri, ci⟩
      rcases hj : finProdFinEquiv.symm j with ⟨rj, cj⟩
      have hsi : finCongr (Nat.mul_add r p q) (σ' i) = σ i := by simp [σ']
      have hsj : finCongr (Nat.mul_add r p q) (σ' j) = σ j := by simp [σ']
      have hi' : i = finProdFinEquiv (ri, ci) := (Equiv.symm_apply_eq finProdFinEquiv).mp hi
      have hj' : j = finProdFinEquiv (rj, cj) := (Equiv.symm_apply_eq finProdFinEquiv).mp hj
      have hL (rx : Fin r) (px : Fin p) :
          σ (finProdFinEquiv (rx, Fin.castAdd q px)) =
            Fin.castAdd (r * q) (finProdFinEquiv (rx, px)) := by
        dsimp [σ]; simp [Equiv.prodSumDistrib]
      have hR (rx : Fin r) (qx : Fin q) :
          σ (finProdFinEquiv (rx, Fin.natAdd p qx)) =
            Fin.natAdd (r * p) (finProdFinEquiv (rx, qx)) := by
        dsimp [σ]; simp [Equiv.prodSumDistrib]
      rw [reindexMatrix_apply, hsi, hsj, repeatBlockMatrix_apply, hi, hj, hi', hj']
      refine Fin.addCases (fun pi ↦ Fin.addCases (fun pj ↦ ?_) (fun qj ↦ ?_) cj)
        (fun qi ↦ Fin.addCases (fun pj ↦ ?_) (fun qj ↦ ?_) cj) ci
      · have hpi1 : (Fin.castAdd (r * q) (finProdFinEquiv (ri, pi))).1 < r * p :=
          (finProdFinEquiv (ri, pi)).2
        have hpj1 : (Fin.castAdd (r * q) (finProdFinEquiv (rj, pj))).1 < r * p :=
          (finProdFinEquiv (rj, pj)).2
        have hpi2 : (Fin.castAdd q pi).1 < p := pi.2
        have hpj2 : (Fin.castAdd q pj).1 < p := pj.2
        rw [hL ri pi, hL rj pj, blockDiagMatrix_apply]
        simp only [hpi1, hpj1, ↓reduceDIte, repeatBlockMatrix_apply,
          blockDiagMatrix_apply, hpi2, hpj2]
        have hfi : (⟨(Fin.castAdd (r * q) (finProdFinEquiv (ri, pi))).1, hpi1⟩ : Fin (r * p)) =
            finProdFinEquiv (ri, pi) := Fin.ext rfl
        have hfj : (⟨(Fin.castAdd (r * q) (finProdFinEquiv (rj, pj))).1, hpj1⟩ : Fin (r * p)) =
            finProdFinEquiv (rj, pj) := Fin.ext rfl
        rw [hfi, hfj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        by_cases hrirj : ri = rj
        · subst hrirj; simp only [↓reduceIte]; rfl
        · simp only [hrirj, ↓reduceIte]
      · have hpi1 : (Fin.castAdd (r * q) (finProdFinEquiv (ri, pi))).1 < r * p :=
          (finProdFinEquiv (ri, pi)).2
        have hqj1 : ¬ (Fin.natAdd (r * p) (finProdFinEquiv (rj, qj))).1 < r * p := by
          simp [Fin.natAdd]
        have hpi2 : (Fin.castAdd q pi).1 < p := pi.2
        have hqj2 : ¬ (Fin.natAdd p qj).1 < p := by simp [Fin.natAdd]
        rw [hL ri pi, hR rj qj, blockDiagMatrix_apply]
        simp only [hpi1, hqj1, ↓reduceDIte, blockDiagMatrix_apply, hpi2, hqj2, ite_self]
      · have hqi1 : ¬ (Fin.natAdd (r * p) (finProdFinEquiv (ri, qi))).1 < r * p := by
          simp [Fin.natAdd]
        have hpj1 : (Fin.castAdd (r * q) (finProdFinEquiv (rj, pj))).1 < r * p :=
          (finProdFinEquiv (rj, pj)).2
        have hqi2 : ¬ (Fin.natAdd p qi).1 < p := by simp [Fin.natAdd]
        have hpj2 : (Fin.castAdd q pj).1 < p := pj.2
        rw [hR ri qi, hL rj pj, blockDiagMatrix_apply]
        simp only [hqi1, hpj1, ↓reduceDIte, blockDiagMatrix_apply, hqi2, hpj2, ite_self]
      · have hqi1 : ¬ (Fin.natAdd (r * p) (finProdFinEquiv (ri, qi))).1 < r * p := by
          simp [Fin.natAdd]
        have hqj1 : ¬ (Fin.natAdd (r * p) (finProdFinEquiv (rj, qj))).1 < r * p := by
          simp [Fin.natAdd]
        have hqi2 : ¬ (Fin.natAdd p qi).1 < p := by simp [Fin.natAdd]
        have hqj2 : ¬ (Fin.natAdd p qj).1 < p := by simp [Fin.natAdd]
        rw [hR ri qi, hR rj qj, blockDiagMatrix_apply]
        simp only [hqi1, hqj1, ↓reduceDIte, repeatBlockMatrix_apply, blockDiagMatrix_apply,
          hqi2, hqj2]
        have hsubi :
            (finProdFinEquiv.symm
              (⟨(Fin.natAdd (r * p) (finProdFinEquiv (ri, qi))).1 - r * p,
                Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hqi1)
                  (Fin.natAdd (r * p) (finProdFinEquiv (ri, qi))).2⟩ : Fin (r * q))) =
              (ri, qi) := by
          have h : (⟨(Fin.natAdd (r * p) (finProdFinEquiv (ri, qi))).1 - r * p,
              Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hqi1)
                (Fin.natAdd (r * p) (finProdFinEquiv (ri, qi))).2⟩ : Fin (r * q)) =
              finProdFinEquiv (ri, qi) := Fin.ext (by simp [Fin.natAdd])
          rw [h, Equiv.symm_apply_apply]
        have hsubj :
            (finProdFinEquiv.symm
              (⟨(Fin.natAdd (r * p) (finProdFinEquiv (rj, qj))).1 - r * p,
                Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hqj1)
                  (Fin.natAdd (r * p) (finProdFinEquiv (rj, qj))).2⟩ : Fin (r * q))) =
              (rj, qj) := by
          have h : (⟨(Fin.natAdd (r * p) (finProdFinEquiv (rj, qj))).1 - r * p,
              Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hqj1)
                (Fin.natAdd (r * p) (finProdFinEquiv (rj, qj))).2⟩ : Fin (r * q)) =
              finProdFinEquiv (rj, qj) := Fin.ext (by simp [Fin.natAdd])
          rw [h, Equiv.symm_apply_apply]
        rw [hsubi, hsubj]
        by_cases hrirj : ri = rj
        · subst hrirj; simp [Fin.natAdd]
        · simp only [hrirj, ↓reduceIte]
  refine ⟨cuntzSubequiv_of_perm
      (repeatBlockMatrix_nonneg r (blockDiagMatrix_nonneg hX hY)) σ' hentry, ?_⟩
  refine cuntzSubequiv_of_perm
      (reindexMatrix_nonneg _
        (blockDiagMatrix_nonneg (repeatBlockMatrix_nonneg r hX) (repeatBlockMatrix_nonneg r hY)))
      σ'.symm fun i j ↦ ?_
  have h := hentry (σ'.symm i) (σ'.symm j)
  simpa only [Equiv.apply_symm_apply] using h.symm

private lemma extend_inj_fin_local {K M : ℕ} (f g : Fin K → Fin M)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : Fin M ≃ Fin M, ∀ p : Fin K, σ (f p) = g p := by
  classical
  let e_fg : Set.range f ≃ Set.range g :=
    (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  have hcard : Fintype.card {x : Fin M // x ∉ Set.range f} =
      Fintype.card {y : Fin M // y ∉ Set.range g} := by
    have h1 := Fintype.card_subtype_compl (fun x : Fin M ↦ x ∈ Set.range f)
    have h2 := Fintype.card_subtype_compl (fun y : Fin M ↦ y ∈ Set.range g)
    have hr1 : Fintype.card {x : Fin M // x ∈ Set.range f} = K := by
      rw [← Fintype.card_congr (Equiv.ofInjective f hf), Fintype.card_fin]
    have hr2 : Fintype.card {y : Fin M // y ∈ Set.range g} = K := by
      rw [← Fintype.card_congr (Equiv.ofInjective g hg), Fintype.card_fin]
    omega
  let e_compl : {x : Fin M // x ∉ Set.range f} ≃ {y : Fin M // y ∉ Set.range g} :=
    Fintype.equivOfCardEq hcard
  refine ⟨(Equiv.sumCompl (fun x : Fin M ↦ x ∈ Set.range f)).symm.trans
    ((Equiv.sumCongr e_fg e_compl).trans
      (Equiv.sumCompl (fun y : Fin M ↦ y ∈ Set.range g))), fun p ↦ ?_⟩
  have hp : f p ∈ Set.range f := ⟨p, rfl⟩
  simp [hp, e_fg]

lemma padToMatrix_blockDiagMatrix_cuntzEquiv {n m M₁ M₂ : ℕ} (hn : n ≤ M₁) (hm : m ≤ M₂)
    {X : CStarMatrix (Fin n) (Fin n) E} {Y : CStarMatrix (Fin m) (Fin m) E}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    CStarAlgebra.CuntzEquiv
      (padToMatrix (M₁ + M₂) (blockDiagMatrix X Y))
      (blockDiagMatrix (padToMatrix M₁ X) (padToMatrix M₂ Y)) := by
  let f : Fin (n + m) → Fin (M₁ + M₂) :=
    Fin.addCases (fun i ↦ Fin.castAdd M₂ ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩)
      (fun j ↦ Fin.natAdd M₁ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩)
  let g : Fin (n + m) → Fin (M₁ + M₂) :=
    fun p ↦ ⟨p.1, Nat.lt_of_lt_of_le p.2 (Nat.add_le_add hn hm)⟩
  have hf_cast (i : Fin n) :
      f (Fin.castAdd m i) = Fin.castAdd M₂ ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩ := by simp [f]
  have hf_nat (j : Fin m) :
      f (Fin.natAdd n j) = Fin.natAdd M₁ ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ := by simp [f]
  have hf : Function.Injective f := by
    intro p q hpq
    induction p using Fin.addCases with
    | left pi =>
      induction q using Fin.addCases with
      | left pj =>
        rw [hf_cast, hf_cast] at hpq
        have hv := congrArg Fin.val hpq
        simp only [Fin.val_castAdd] at hv
        exact congrArg (Fin.castAdd m) (Fin.ext hv)
      | right qj =>
        rw [hf_cast, hf_nat] at hpq
        have hv := congrArg Fin.val hpq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
    | right qi =>
      induction q using Fin.addCases with
      | left pj =>
        rw [hf_nat, hf_cast] at hpq
        have hv := congrArg Fin.val hpq
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      | right qj =>
        rw [hf_nat, hf_nat] at hpq
        have hv := congrArg Fin.val hpq
        simp only [Fin.val_natAdd] at hv
        exact congrArg (Fin.natAdd n) (Fin.ext (by omega))
  have hg : Function.Injective g := fun p q hpq ↦
    Fin.ext (congrArg (Fin.val : Fin (M₁ + M₂) → ℕ) hpq)
  obtain ⟨σ, hσ⟩ := extend_inj_fin_local f g hf hg
  have hcast_eq {k : Fin (M₁ + M₂)} {hk : k.1 < n} :
      σ.symm k = Fin.castAdd M₂ ⟨k.1, Nat.lt_of_lt_of_le hk hn⟩ := by
    have hk_eq : k = g (Fin.castAdd m ⟨k.1, hk⟩) := Fin.ext rfl
    conv_lhs => rw [hk_eq]
    rw [← hσ (Fin.castAdd m ⟨k.1, hk⟩), Equiv.symm_apply_apply, hf_cast]
  have hnat_eq {k : Fin (M₁ + M₂)} (hk1 : k.1 < n + m) (hk2 : ¬ k.1 < n) :
      σ.symm k = Fin.natAdd M₁ ⟨k.1 - n, Nat.lt_of_lt_of_le (by omega) hm⟩ := by
    have hk_eq : k = g (Fin.natAdd n ⟨k.1 - n, by omega⟩) := by
      ext; simp [g, Fin.natAdd]; omega
    conv_lhs => rw [hk_eq]
    rw [← hσ (Fin.natAdd n ⟨k.1 - n, by omega⟩), Equiv.symm_apply_apply, hf_nat]
  have hentry : ∀ i j : Fin (M₁ + M₂),
      blockDiagMatrix (padToMatrix M₁ X) (padToMatrix M₂ Y) (σ.symm i) (σ.symm j) =
        padToMatrix (M₁ + M₂) (blockDiagMatrix X Y) i j := by
    intro i j
    have hi_inv {k : Fin (M₁ + M₂)} (hk : ¬ k.1 < n + m) :
        (∀ _ : (σ.symm k).1 < M₁, ¬ (σ.symm k).1 < n) ∧
        (∀ _ : ¬ (σ.symm k).1 < M₁, ¬ (σ.symm k).1 - M₁ < m) := by
      refine ⟨fun _ hlt ↦ hk ?_, fun _ hlt ↦ hk ?_⟩
      · have hcast : σ.symm k = f (Fin.castAdd m ⟨(σ.symm k).1, hlt⟩) := by
          rw [hf_cast]; ext; rfl
        have hkg : k = g (Fin.castAdd m ⟨(σ.symm k).1, hlt⟩) := by
          rw [← hσ, ← hcast, Equiv.apply_symm_apply]
        rw [hkg]; exact (Fin.castAdd m ⟨(σ.symm k).1, hlt⟩).2
      · have hnat : σ.symm k = f (Fin.natAdd n ⟨(σ.symm k).1 - M₁, hlt⟩) := by
          rw [hf_nat]; ext; simp [Fin.natAdd]; omega
        have hkg : k = g (Fin.natAdd n ⟨(σ.symm k).1 - M₁, hlt⟩) := by
          rw [← hσ, ← hnat, Equiv.apply_symm_apply]
        rw [hkg]; exact (Fin.natAdd n ⟨(σ.symm k).1 - M₁, hlt⟩).2
    by_cases hi : i.1 < n + m
    · by_cases hj : j.1 < n + m
      · rw [padToMatrix_apply]; simp only [hi, hj, ↓reduceDIte]
        by_cases hi1 : i.1 < n
        · have hsi := hcast_eq (k := i) (hk := hi1)
          by_cases hj1 : j.1 < n
          · have hsj := hcast_eq (k := j) (hk := hj1)
            have hM1i : (Fin.castAdd M₂ ⟨i.1, Nat.lt_of_lt_of_le hi1 hn⟩).1 < M₁ :=
              Nat.lt_of_lt_of_le hi1 hn
            have hM1j : (Fin.castAdd M₂ ⟨j.1, Nat.lt_of_lt_of_le hj1 hn⟩).1 < M₁ :=
              Nat.lt_of_lt_of_le hj1 hn
            rw [hsi, hsj, blockDiagMatrix_apply]
            simp only [hM1i, hM1j, ↓reduceDIte]
            simp only [padToMatrix_apply, Fin.val_castAdd, hi1, hj1, ↓reduceDIte,
              blockDiagMatrix_apply]
          · have hsj := hnat_eq (k := j) hj hj1
            have hM1i : (Fin.castAdd M₂ ⟨i.1, Nat.lt_of_lt_of_le hi1 hn⟩).1 < M₁ :=
              Nat.lt_of_lt_of_le hi1 hn
            have hM1j : ¬ (Fin.natAdd M₁ ⟨j.1 - n, Nat.lt_of_lt_of_le (by omega) hm⟩).1 < M₁ := by
              simp [Fin.natAdd]
            rw [hsi, hsj, blockDiagMatrix_apply]
            simp only [hM1i, hM1j, ↓reduceDIte, blockDiagMatrix_apply, hi1, hj1]
        · have hsi := hnat_eq (k := i) hi hi1
          by_cases hj1 : j.1 < n
          · have hsj := hcast_eq (k := j) (hk := hj1)
            have hM1i : ¬ (Fin.natAdd M₁ ⟨i.1 - n, Nat.lt_of_lt_of_le (by omega) hm⟩).1 < M₁ := by
              simp [Fin.natAdd]
            have hM1j : (Fin.castAdd M₂ ⟨j.1, Nat.lt_of_lt_of_le hj1 hn⟩).1 < M₁ :=
              Nat.lt_of_lt_of_le hj1 hn
            rw [hsi, hsj, blockDiagMatrix_apply]
            simp only [hM1i, hM1j, ↓reduceDIte, blockDiagMatrix_apply, hi1, hj1]
          · have hsj := hnat_eq (k := j) hj hj1
            have hM1i : ¬ (Fin.natAdd M₁ ⟨i.1 - n, Nat.lt_of_lt_of_le (by omega) hm⟩).1 < M₁ := by
              simp [Fin.natAdd]
            have hM1j : ¬ (Fin.natAdd M₁ ⟨j.1 - n, Nat.lt_of_lt_of_le (by omega) hm⟩).1 < M₁ := by
              simp [Fin.natAdd]
            have hi2 : (Fin.natAdd M₁ ⟨i.1 - n, Nat.lt_of_lt_of_le (by omega) hm⟩).1 - M₁ < m := by
              simp [Fin.natAdd]; omega
            have hj2 : (Fin.natAdd M₁ ⟨j.1 - n, Nat.lt_of_lt_of_le (by omega) hm⟩).1 - M₁ < m := by
              simp [Fin.natAdd]; omega
            rw [hsi, hsj, blockDiagMatrix_apply]
            simp only [hM1i, hM1j, ↓reduceDIte, padToMatrix_apply, hi2, hj2, blockDiagMatrix_apply,
              hi1, hj1]
            simp [Fin.natAdd]
      · have hj' := hi_inv hj
        rw [padToMatrix_apply]; simp only [hi, hj, ↓reduceDIte, blockDiagMatrix_apply]
        by_cases h1 : (σ.symm i).1 < M₁ <;> by_cases h2 : (σ.symm j).1 < M₁
        · simp only [h1, h2, ↓reduceDIte, padToMatrix_apply, hj'.1 h2]; split_ifs <;> rfl
        · simp [h1, h2]
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceDIte, padToMatrix_apply, hj'.2 h2]; split_ifs <;> rfl
    · have hi' := hi_inv hi
      rw [padToMatrix_apply]; simp only [hi, ↓reduceDIte, blockDiagMatrix_apply]
      by_cases h1 : (σ.symm i).1 < M₁ <;> by_cases h2 : (σ.symm j).1 < M₁
      · simp only [h1, h2, ↓reduceDIte, padToMatrix_apply, hi'.1 h1]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceDIte, padToMatrix_apply, hi'.2 h1]
  refine ⟨cuntzSubequiv_of_perm
      (padToMatrix_nonneg (Nat.add_le_add hn hm) (blockDiagMatrix_nonneg hX hY)) σ.symm hentry, ?_⟩
  refine cuntzSubequiv_of_perm
      (blockDiagMatrix_nonneg (padToMatrix_nonneg hn hX) (padToMatrix_nonneg hm hY))
      σ fun i j ↦ ?_
  have h := hentry (σ i) (σ j)
  simpa only [Equiv.symm_apply_apply] using h.symm

private noncomputable def reindexMatrixEquiv {m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂) :
    CStarMatrix (Fin m₂) (Fin m₂) E →⋆ₙₐ[ℂ] CStarMatrix (Fin m₁) (Fin m₁) E where
  toFun := reindexMatrix e
  map_mul' a b := by
    ext i j
    simp only [reindexMatrix_apply, CStarMatrix.mul_apply]
    exact (Fintype.sum_equiv e (fun x ↦ a (e i) (e x) * b (e x) (e j))
      (fun y ↦ a (e i) y * b y (e j)) fun _ ↦ rfl).symm
  map_add' _ _ := by ext i j; simp [reindexMatrix_apply]
  map_zero' := by ext i j; simp [reindexMatrix_apply]
  map_smul' _ _ := by ext i j; simp [reindexMatrix_apply]
  map_star' _ := by ext i j; simp [reindexMatrix_apply, CStarMatrix.star_apply]

lemma padToMatrix_add_block_cuntzSubequiv_blockDiagMatrix {M : ℕ}
    {u v : CStarMatrix (Fin M) (Fin M) E} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    CStarAlgebra.CuntzSubequiv (padToMatrix (M + M) (u + v)) (blockDiagMatrix u v) := by
  let F := CStarMatrix (Fin M) (Fin M) E
  have h1 := flattenEquiv_cuntzSubequiv (n := M) (k := 2)
    (padToMatrix_add_cuntzSubequiv_blockDiagMatrix (A := F) hu hv)
  rw [flattenEquiv_padToMatrix_ofOne] at h1
  have h2 := flattenEquiv_blockDiagMatrix (k₁ := 1) (k₂ := 1) (n := M)
    (StabilizedPos.ofOne hu).nonneg (StabilizedPos.ofOne hv).nonneg
  have hflat1 (w : F) (hw : 0 ≤ w) :
      flattenEquiv 1 M (StabilizedPos.ofOne hw).mat =
        reindexMatrix (finCongr (Nat.one_mul M)) w := by
    ext i j
    have hm : (StabilizedPos.ofOne hw).mat (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 =
        w := StabilizedPos.ofOne_mat_apply hw _ _
    change (StabilizedPos.ofOne hw).mat (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
      (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 = _
    rw [hm, reindexMatrix_apply]
    have hmod_i : (finProdFinEquiv.symm i).2 = finCongr (Nat.one_mul M) i := by
      ext; simp [Fin.modNat, Nat.mod_eq_of_lt (by omega : i.1 < M)]
    have hmod_j : (finProdFinEquiv.symm j).2 = finCongr (Nat.one_mul M) j := by
      ext; simp [Fin.modNat, Nat.mod_eq_of_lt (by omega : j.1 < M)]
    rw [hmod_i, hmod_j]
  have hreidx_add :
      CStarAlgebra.CuntzSubequiv (padToMatrix (M + M) (u + v))
        (reindexMatrix (finCongr (Nat.two_mul M).symm) (padToMatrix (2 * M) (u + v))) := by
    refine cuntzSubequiv_of_perm (padToMatrix_nonneg (by omega) (add_nonneg hu hv))
      (Equiv.refl (Fin (M + M))) fun i j ↦ ?_
    simp only [Equiv.refl_apply, reindexMatrix_apply, padToMatrix_apply, finCongr_apply,
      Fin.val_cast]
  have h_mid :
      CStarAlgebra.CuntzSubequiv
        (reindexMatrix (finCongr (Nat.two_mul M).symm) (padToMatrix (2 * M) (u + v)))
        (reindexMatrix (finCongr (Nat.two_mul M).symm)
          (reindexMatrix (finCongr (Nat.add_mul 1 1 M))
            (blockDiagMatrix (flattenEquiv 1 M (StabilizedPos.ofOne hu).mat)
              (flattenEquiv 1 M (StabilizedPos.ofOne hv).mat)))) :=
    CStarAlgebra.CuntzSubequiv.map (reindexMatrixEquiv (E := E) (finCongr (Nat.two_mul M).symm))
      (h1.trans h2.1)
  have hreidx_2M :
      CStarAlgebra.CuntzSubequiv
        (reindexMatrix (finCongr (Nat.two_mul M).symm)
          (reindexMatrix (finCongr (Nat.add_mul 1 1 M))
            (blockDiagMatrix (flattenEquiv 1 M (StabilizedPos.ofOne hu).mat)
              (flattenEquiv 1 M (StabilizedPos.ofOne hv).mat))))
        (blockDiagMatrix u v) := by
    refine cuntzSubequiv_of_perm
      (reindexMatrix_nonneg _ (reindexMatrix_nonneg _
        (blockDiagMatrix_nonneg (flattenEquiv_nonneg (StabilizedPos.ofOne hu).nonneg)
          (flattenEquiv_nonneg (StabilizedPos.ofOne hv).nonneg))))
      (Equiv.refl (Fin (M + M))) fun i j ↦ ?_
    simp only [Equiv.refl_apply, reindexMatrix_apply, hflat1 u hu, hflat1 v hv, finCongr_apply]
    by_cases hi : i.1 < M <;> by_cases hj : j.1 < M
    · have hi1 : (⟨i.1, by omega⟩ : Fin (1 * M + 1 * M)).1 < 1 * M := by simpa using hi
      have hj1 : (⟨j.1, by omega⟩ : Fin (1 * M + 1 * M)).1 < 1 * M := by simpa using hj
      rw [blockDiagMatrix_apply]
      simp only [Fin.val_cast, hi1, hj1, ↓reduceDIte, reindexMatrix_apply, blockDiagMatrix_apply,
        hi, hj]
      exact congr_arg₂ u (Fin.ext (by simp)) (Fin.ext (by simp))
    · have hi1 : (⟨i.1, by omega⟩ : Fin (1 * M + 1 * M)).1 < 1 * M := by simpa using hi
      have hj1 : ¬ (⟨j.1, by omega⟩ : Fin (1 * M + 1 * M)).1 < 1 * M := by simpa using hj
      rw [blockDiagMatrix_apply]
      simp only [Fin.val_cast, hi1, hj1, ↓reduceDIte, blockDiagMatrix_apply, hi, hj]
    · have hi1 : ¬ (⟨i.1, by omega⟩ : Fin (1 * M + 1 * M)).1 < 1 * M := by simpa using hi
      have hj1 : (⟨j.1, by omega⟩ : Fin (1 * M + 1 * M)).1 < 1 * M := by simpa using hj
      rw [blockDiagMatrix_apply]
      simp only [Fin.val_cast, hi1, hj1, ↓reduceDIte, blockDiagMatrix_apply, hi, hj]
    · have hi1 : ¬ (⟨i.1, by omega⟩ : Fin (1 * M + 1 * M)).1 < 1 * M := by simpa using hi
      have hj1 : ¬ (⟨j.1, by omega⟩ : Fin (1 * M + 1 * M)).1 < 1 * M := by simpa using hj
      rw [blockDiagMatrix_apply]
      simp only [Fin.val_cast, hi1, hj1, ↓reduceDIte, reindexMatrix_apply, blockDiagMatrix_apply,
        hi, hj]
      exact congr_arg₂ v (Fin.ext (by simp)) (Fin.ext (by simp))
  exact hreidx_add.trans (h_mid.trans hreidx_2M)

lemma stabCuntzSubequiv_of_le_pad {nx ny M₁ M₂ : ℕ}
    (hxM : nx ≤ M₁) (hyM : ny ≤ M₁) (hM : M₁ ≤ M₂)
    {X : CStarMatrix (Fin nx) (Fin nx) E} {Y : CStarMatrix (Fin ny) (Fin ny) E}
    (hXY : CStarAlgebra.CuntzSubequiv (padToMatrix M₁ X) (padToMatrix M₁ Y)) :
    CStarAlgebra.CuntzSubequiv (padToMatrix M₂ X) (padToMatrix M₂ Y) := by
  rw [← padToMatrix_padToMatrix hxM X, ← padToMatrix_padToMatrix hyM Y]
  exact padToMatrix_cuntzSubequiv hM hXY

/-- Monotonicity down along zero-padding: if $X \oplus 0 \precsim Y \oplus 0$ at size $M_2$,
then $X \oplus 0 \precsim Y \oplus 0$ at any smaller size $M_1 \ge \max(n_X, n_Y)$. -/
lemma stabCuntzSubequiv_of_pad_le {nx ny M₁ M₂ : ℕ}
    (hxM : nx ≤ M₁) (hyM : ny ≤ M₁) (hM : M₁ ≤ M₂)
    {X : CStarMatrix (Fin nx) (Fin nx) E} {Y : CStarMatrix (Fin ny) (Fin ny) E}
    (hXY : CStarAlgebra.CuntzSubequiv (padToMatrix M₂ X) (padToMatrix M₂ Y)) :
    CStarAlgebra.CuntzSubequiv (padToMatrix M₁ X) (padToMatrix M₁ Y) := by
  intro δ hδ
  rw [← padToMatrix_padToMatrix hxM (N := M₂) X, ← padToMatrix_padToMatrix hyM (N := M₂) Y] at hXY
  obtain ⟨d, hd⟩ := hXY δ hδ
  let d' : CStarMatrix (Fin M₁) (Fin M₁) E :=
    CStarMatrix.ofMatrix <| Matrix.of fun p q ↦
      d ⟨p.1, Nat.lt_of_lt_of_le p.2 hM⟩ ⟨q.1, Nat.lt_of_lt_of_le q.2 hM⟩
  refine ⟨d', ?_⟩
  have hsub_le :
      ‖star d' * padToMatrix M₁ Y * d' - padToMatrix M₁ X‖ ≤
        ‖star d * padToMatrix M₂ (padToMatrix M₁ Y) * d -
          padToMatrix M₂ (padToMatrix M₁ X)‖ := by
    rw [CStarMatrix.norm_def, CStarMatrix.norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    let vS : C⋆ᵐᵒᵈ(E, Fin M₂ → E) :=
      (WithCStarModule.equiv E (Fin M₂ → E)).symm fun i : Fin M₂ ↦
        if hi : i.1 < M₁ then v ⟨i.1, hi⟩ else 0
    have hvS : ‖vS‖ ≤ ‖v‖ := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hM
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg v) |>.2
      rw [WithCStarModule.pi_norm_sq, WithCStarModule.pi_norm_sq, Fin.sum_univ_add]
      have hrest : (∑ i : Fin r, inner E (vS (Fin.natAdd M₁ i)) (vS (Fin.natAdd M₁ i))) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          simp [vS, WithCStarModule.equiv_symm_pi_apply]
      have hfirst :
          (∑ i : Fin M₁, inner E (vS (Fin.castAdd r i)) (vS (Fin.castAdd r i))) =
            ∑ i : Fin M₁, inner E (v i) (v i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          simp [vS, Fin.castAdd, i.2, WithCStarModule.equiv_symm_pi_apply]
      rw [hrest, hfirst, add_zero]
    have happly : ∀ p : Fin M₁,
        CStarMatrix.toCLM (star d' * padToMatrix M₁ Y * d' - padToMatrix M₁ X) v p =
          CStarMatrix.toCLM
            (star d * padToMatrix M₂ (padToMatrix M₁ Y) * d -
              padToMatrix M₂ (padToMatrix M₁ X))
            vS ⟨p.1, Nat.lt_of_lt_of_le p.2 hM⟩ := by
      intro p
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hM
      simp only [CStarMatrix.toCLM_apply_eq_sum, WithCStarModule.equiv_symm_pi_apply]
      rw [Fin.sum_univ_add]
      have hrest :
          (∑ q : Fin r, vS (Fin.natAdd M₁ q) *
            (star d * padToMatrix (M₁ + r) (padToMatrix M₁ Y) * d -
              padToMatrix (M₁ + r) (padToMatrix M₁ X))
              (Fin.natAdd M₁ q) ⟨p.1, Nat.lt_of_lt_of_le p.2 hM⟩) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by
          simp [vS, WithCStarModule.equiv_symm_pi_apply]
      rw [hrest, add_zero]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hv_eq : vS (Fin.castAdd r q) = v q := by
        simp [vS, Fin.castAdd, q.2, WithCStarModule.equiv_symm_pi_apply]
      rw [hv_eq]
      congr 1
      have hpad_cc {nx₀ : ℕ} (Z : CStarMatrix (Fin nx₀) (Fin nx₀) E) (x y : Fin M₁) :
          padToMatrix (M₁ + r) (padToMatrix M₁ Z) (Fin.castAdd r x) (Fin.castAdd r y) =
            padToMatrix M₁ Z x y := by
        simp only [padToMatrix_apply, Fin.val_castAdd, x.2, y.2, ↓reduceDIte]
      have hpad_nr {nx₀ : ℕ} (Z : CStarMatrix (Fin nx₀) (Fin nx₀) E)
          (x : Fin M₁) (y : Fin r) :
          padToMatrix (M₁ + r) (padToMatrix M₁ Z) (Fin.castAdd r x) (Fin.natAdd M₁ y) = 0 := by
        simp [padToMatrix_apply, Fin.natAdd]
      have hpad_rn {nx₀ : ℕ} (Z : CStarMatrix (Fin nx₀) (Fin nx₀) E)
          (x : Fin r) (y : Fin (M₁ + r)) :
          padToMatrix (M₁ + r) (padToMatrix M₁ Z) (Fin.natAdd M₁ x) y = 0 := by
        simp [padToMatrix_apply, Fin.natAdd]
      have hcast_p : ∀ hp : p.1 < M₁ + r, (⟨p.1, hp⟩ : Fin (M₁ + r)) = Fin.castAdd r p :=
        fun _ ↦ rfl
      rw [CStarMatrix.sub_apply, CStarMatrix.sub_apply, hcast_p, hpad_cc X q p]
      congr 1
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, d',
        CStarMatrix.ofMatrix_apply, Matrix.of_apply]
      rw [Fin.sum_univ_add]
      have hrx : (∑ x : Fin r,
          (∑ x_1 : Fin (M₁ + r),
            star (d x_1 (Fin.castAdd r q)) *
              padToMatrix (M₁ + r) (padToMatrix M₁ Y) x_1 (Fin.natAdd M₁ x)) *
            d (Fin.natAdd M₁ x) (Fin.castAdd r p)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hinner : (∑ x_1 : Fin (M₁ + r),
            star (d x_1 (Fin.castAdd r q)) *
              padToMatrix (M₁ + r) (padToMatrix M₁ Y) x_1 (Fin.natAdd M₁ x)) = 0 := by
          rw [Fin.sum_univ_add]
          have ha : (∑ x_1 : Fin M₁,
              star (d (Fin.castAdd r x_1) (Fin.castAdd r q)) *
                padToMatrix (M₁ + r) (padToMatrix M₁ Y)
                  (Fin.castAdd r x_1) (Fin.natAdd M₁ x)) = 0 :=
            Finset.sum_eq_zero fun x_1 _ ↦ by rw [hpad_nr Y x_1 x, mul_zero]
          have hb : (∑ x_1 : Fin r,
              star (d (Fin.natAdd M₁ x_1) (Fin.castAdd r q)) *
                padToMatrix (M₁ + r) (padToMatrix M₁ Y)
                  (Fin.natAdd M₁ x_1) (Fin.natAdd M₁ x)) = 0 :=
            Finset.sum_eq_zero fun x_1 _ ↦ by rw [hpad_rn Y x_1 _, mul_zero]
          rw [ha, hb, add_zero]
        rw [hinner, zero_mul]
      rw [hrx, add_zero]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1
      rw [Fin.sum_univ_add]
      have hry : (∑ x_1 : Fin r,
          star (d (Fin.natAdd M₁ x_1) (Fin.castAdd r q)) *
            padToMatrix (M₁ + r) (padToMatrix M₁ Y)
              (Fin.natAdd M₁ x_1) (Fin.castAdd r x)) = 0 :=
        Finset.sum_eq_zero fun x_1 _ ↦ by rw [hpad_rn Y x_1 _, mul_zero]
      rw [hry, add_zero]
      refine Finset.sum_congr rfl fun x_1 _ ↦ ?_
      rw [hpad_cc Y x_1 x]
      rfl
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hM
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg v)) |>.2
    let Z₁ := star d' * padToMatrix M₁ Y * d' - padToMatrix M₁ X
    let Z₂ := star d * padToMatrix (M₁ + r) (padToMatrix M₁ Y) * d -
      padToMatrix (M₁ + r) (padToMatrix M₁ X)
    change ‖CStarMatrix.toCLM Z₁ v‖ ^ 2 ≤ (‖CStarMatrix.toCLM Z₂‖ * ‖v‖) ^ 2
    rw [WithCStarModule.pi_norm_sq]
    have hsum1 :
        (∑ i : Fin M₁, inner E (CStarMatrix.toCLM Z₁ v i) (CStarMatrix.toCLM Z₁ v i)) =
          ∑ i : Fin M₁,
            inner E (CStarMatrix.toCLM Z₂ vS (Fin.castAdd r i))
              (CStarMatrix.toCLM Z₂ vS (Fin.castAdd r i)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [happly i]; rfl
    rw [hsum1]
    have hle1 :
        ‖∑ i : Fin M₁,
          inner E (CStarMatrix.toCLM Z₂ vS (Fin.castAdd r i))
            (CStarMatrix.toCLM Z₂ vS (Fin.castAdd r i))‖ ≤
          ‖(∑ i : Fin M₁,
            inner E (CStarMatrix.toCLM Z₂ vS (Fin.castAdd r i))
              (CStarMatrix.toCLM Z₂ vS (Fin.castAdd r i))) +
          ∑ i : Fin r,
            inner E (CStarMatrix.toCLM Z₂ vS (Fin.natAdd M₁ i))
              (CStarMatrix.toCLM Z₂ vS (Fin.natAdd M₁ i))‖ :=
      CStarAlgebra.norm_le_norm_of_le_of_nonneg
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ CStarModule.inner_self_nonneg))
        (Finset.sum_nonneg fun _ _ ↦ CStarModule.inner_self_nonneg)
    rw [← Fin.sum_univ_add (f := fun j : Fin (M₁ + r) ↦
      inner E (CStarMatrix.toCLM Z₂ vS j) (CStarMatrix.toCLM Z₂ vS j)),
      ← WithCStarModule.pi_norm_sq] at hle1
    have hle2 : ‖CStarMatrix.toCLM Z₂ vS‖ ≤ ‖CStarMatrix.toCLM Z₂‖ * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left hvS (norm_nonneg _))
    exact hle1.trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hle2)
  exact hsub_le.trans_lt hd

/-- Stability of Cuntz subequivalence across arbitrary padding sizes `M₁, M₂ ≥ max nx ny`. -/
lemma stabCuntzSubequiv_change_pad {nx ny M₁ M₂ : ℕ}
    (hxM₁ : nx ≤ M₁) (hyM₁ : ny ≤ M₁) (hxM₂ : nx ≤ M₂) (hyM₂ : ny ≤ M₂)
    {X : CStarMatrix (Fin nx) (Fin nx) E} {Y : CStarMatrix (Fin ny) (Fin ny) E}
    (hXY : CStarAlgebra.CuntzSubequiv (padToMatrix M₁ X) (padToMatrix M₁ Y)) :
    CStarAlgebra.CuntzSubequiv (padToMatrix M₂ X) (padToMatrix M₂ Y) := by
  rcases le_total M₁ M₂ with hM | hM
  · exact stabCuntzSubequiv_of_le_pad hxM₁ hyM₁ hM hXY
  · exact stabCuntzSubequiv_of_pad_le hxM₂ hyM₂ hM hXY

omit [PartialOrder E] [StarOrderedRing E] in
lemma repeatBlockMatrix_two_eq_blockDiag {n : ℕ} (hn : 1 ≤ n)
    (X : CStarMatrix (Fin n) (Fin n) E) :
    repeatBlockMatrix 2 X = reindexMatrix (finCongr (Nat.two_mul n)) (blockDiagMatrix X X) := by
  ext i j
  simp only [repeatBlockMatrix_apply, reindexMatrix_apply, blockDiagMatrix_apply,
    finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, finCongr_apply, Fin.val_cast]
  by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
  · simp [hi, hj, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]
  · have hdi : (⟨i.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr i.2⟩ : Fin 2) = 0 :=
      Fin.ext (Nat.div_eq_of_lt hi)
    have hdj : (⟨j.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr j.2⟩ : Fin 2) = 1 :=
      Fin.ext (by
        have h1 : 1 ≤ j.1 / n := (Nat.le_div_iff_mul_le hn).mpr (by simpa using Nat.le_of_not_lt hj)
        have h2 : j.1 / n < 2 := (Nat.div_lt_iff_lt_mul hn).mpr j.2
        simp only [Fin.val_one]; omega)
    simp [hi, hj, hdi, hdj]
  · have hdi : (⟨i.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr i.2⟩ : Fin 2) = 1 :=
      Fin.ext (by
        have h1 : 1 ≤ i.1 / n := (Nat.le_div_iff_mul_le hn).mpr (by simpa using Nat.le_of_not_lt hi)
        have h2 : i.1 / n < 2 := (Nat.div_lt_iff_lt_mul hn).mpr i.2
        simp only [Fin.val_one]; omega)
    have hdj : (⟨j.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr j.2⟩ : Fin 2) = 0 :=
      Fin.ext (Nat.div_eq_of_lt hj)
    simp [hi, hj, hdi, hdj]
  · have hdi : (⟨i.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr i.2⟩ : Fin 2) = 1 :=
      Fin.ext (by
        have h1 : 1 ≤ i.1 / n := (Nat.le_div_iff_mul_le hn).mpr (by simpa using Nat.le_of_not_lt hi)
        have h2 : i.1 / n < 2 := (Nat.div_lt_iff_lt_mul hn).mpr i.2
        simp only [Fin.val_one]; omega)
    have hdj : (⟨j.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr j.2⟩ : Fin 2) = 1 :=
      Fin.ext (by
        have h1 : 1 ≤ j.1 / n := (Nat.le_div_iff_mul_le hn).mpr (by simpa using Nat.le_of_not_lt hj)
        have h2 : j.1 / n < 2 := (Nat.div_lt_iff_lt_mul hn).mpr j.2
        simp only [Fin.val_one]; omega)
    have hmi : i.1 - n = i.1 % n := by
      have h1 : n ≤ i.1 := Nat.le_of_not_lt hi; have h2 : i.1 < 2 * n := i.2
      exact (Nat.mod_eq_sub_mod h1).trans (Nat.mod_eq_of_lt (by omega)) |>.symm
    have hmj : j.1 - n = j.1 % n := by
      have h1 : n ≤ j.1 := Nat.le_of_not_lt hj; have h2 : j.1 < 2 * n := j.2
      exact (Nat.mod_eq_sub_mod h1).trans (Nat.mod_eq_of_lt (by omega)) |>.symm
    simp [hi, hj, hdi, hdj, hmi, hmj]

omit [PartialOrder E] [StarOrderedRing E] in
lemma coe_cutDown_subalgebra (D : NonUnitalStarSubalgebra ℂ E) [IsClosed (D : Set E)]
    (a : D) {s : ℝ} (hs : 0 ≤ s) :
    ((CStarAlgebra.cutDown s a : D) : E) = CStarAlgebra.cutDown s (a : E) := by
  let φ : D →⋆ₙₐ[ℂ] E :=
    { toFun := Subtype.val
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_star' := fun _ ↦ rfl }
  by_cases ha : IsSelfAdjoint a
  · have haE : IsSelfAdjoint (a : E) := congrArg Subtype.val ha
    change φ (CStarAlgebra.cutDown s a) = CStarAlgebra.cutDown s (φ a)
    rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
    exact φ.map_cfcₙ (CStarAlgebra.cutFun s) a
      (CStarAlgebra.continuous_cutFun s).continuousOn (CStarAlgebra.cutFun_zero_of_nonneg hs)
      continuous_subtype_val ha haE
  · have haE : ¬ IsSelfAdjoint (a : E) := fun h ↦ ha (Subtype.ext h)
    change ((CStarAlgebra.cutDown s a : D) : E) = CStarAlgebra.cutDown s (a : E)
    rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def,
      cfcₙ_apply_of_not_predicate _ ha, cfcₙ_apply_of_not_predicate _ haE]
    rfl

private lemma blockDiagMatrix_swap_right {M : ℕ} {X Y Z : CStarMatrix (Fin M) (Fin M) E}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) :
    CStarAlgebra.CuntzSubequiv
      (blockDiagMatrix (blockDiagMatrix X Y) Z)
      (blockDiagMatrix (blockDiagMatrix X Z) Y) := by
  let σ : Fin ((M + M) + M) ≃ Fin ((M + M) + M) :=
    finSumFinEquiv.symm.trans <|
      ((finSumFinEquiv.symm.sumCongr (Equiv.refl (Fin M))).trans <|
        ((Equiv.sumAssoc (Fin M) (Fin M) (Fin M)).trans <|
          ((Equiv.refl (Fin M)).sumCongr (Equiv.sumComm (Fin M) (Fin M))).trans
          (Equiv.sumAssoc (Fin M) (Fin M) (Fin M)).symm).trans
        (finSumFinEquiv.sumCongr (Equiv.refl (Fin M)))).trans
      finSumFinEquiv
  refine cuntzSubequiv_of_perm
    (blockDiagMatrix_nonneg (blockDiagMatrix_nonneg hX hY) hZ) σ fun i j ↦ ?_
  have hL1 (a : Fin M) : σ (Fin.castAdd M (Fin.castAdd M a)) = Fin.castAdd M (Fin.castAdd M a) := by
    simp [σ]
  have hL2 (a : Fin M) : σ (Fin.castAdd M (Fin.natAdd M a)) = Fin.natAdd (M + M) a := by
    dsimp [σ]
    simp only [finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_symm_apply_natAdd, Equiv.sumAssoc_apply_inl_inr, Equiv.sumComm_apply]
    rfl
  have hR (a : Fin M) : σ (Fin.natAdd (M + M) a) = Fin.castAdd M (Fin.natAdd M a) := by
    simp [σ]
  have hcc (a b : Fin M) :
      blockDiagMatrix (blockDiagMatrix X Z) Y
        (Fin.castAdd M (Fin.castAdd M a)) (Fin.castAdd M (Fin.castAdd M b)) = X a b := by
    have h1 : (Fin.castAdd M (Fin.castAdd M a)).1 < M + M := (Fin.castAdd M a).2
    have h2 : (Fin.castAdd M (Fin.castAdd M b)).1 < M + M := (Fin.castAdd M b).2
    rw [blockDiagMatrix_apply]
    simp only [h1, h2, ↓reduceDIte]
    rw [blockDiagMatrix_apply]
    simp only [Fin.val_castAdd, a.2, b.2, ↓reduceDIte, Fin.eta]
  have hcn (a b : Fin M) :
      blockDiagMatrix (blockDiagMatrix X Z) Y
        (Fin.castAdd M (Fin.castAdd M a)) (Fin.castAdd M (Fin.natAdd M b)) = 0 := by
    have h1 : (Fin.castAdd M (Fin.castAdd M a)).1 < M + M := (Fin.castAdd M a).2
    have h2 : (Fin.castAdd M (Fin.natAdd M b)).1 < M + M := (Fin.natAdd M b).2
    have h3 : ¬ (Fin.natAdd M b).1 < M := by simp [Fin.natAdd]
    rw [blockDiagMatrix_apply]
    simp only [h1, h2, ↓reduceDIte]
    rw [blockDiagMatrix_apply]
    simp only [Fin.val_castAdd, a.2, h3, ↓reduceDIte]
  have hcr (a b : Fin M) :
      blockDiagMatrix (blockDiagMatrix X Z) Y
        (Fin.castAdd M (Fin.castAdd M a)) (Fin.natAdd (M + M) b) = 0 := by
    have h1 : (Fin.castAdd M (Fin.castAdd M a)).1 < M + M := (Fin.castAdd M a).2
    have h2 : ¬ (Fin.natAdd (M + M) b).1 < M + M := by simp [Fin.natAdd]
    rw [blockDiagMatrix_apply]
    simp only [h1, h2, ↓reduceDIte]
  have hnc (a b : Fin M) :
      blockDiagMatrix (blockDiagMatrix X Z) Y
        (Fin.castAdd M (Fin.natAdd M a)) (Fin.castAdd M (Fin.castAdd M b)) = 0 := by
    have h1 : (Fin.castAdd M (Fin.natAdd M a)).1 < M + M := (Fin.natAdd M a).2
    have h2 : (Fin.castAdd M (Fin.castAdd M b)).1 < M + M := (Fin.castAdd M b).2
    have h3 : ¬ (Fin.natAdd M a).1 < M := by simp [Fin.natAdd]
    rw [blockDiagMatrix_apply]
    simp only [h1, h2, ↓reduceDIte]
    rw [blockDiagMatrix_apply]
    simp only [Fin.val_castAdd, h3, b.2, ↓reduceDIte]
  have hnn (a b : Fin M) :
      blockDiagMatrix (blockDiagMatrix X Z) Y
        (Fin.castAdd M (Fin.natAdd M a)) (Fin.castAdd M (Fin.natAdd M b)) = Z a b := by
    have h1 : (Fin.castAdd M (Fin.natAdd M a)).1 < M + M := (Fin.natAdd M a).2
    have h2 : (Fin.castAdd M (Fin.natAdd M b)).1 < M + M := (Fin.natAdd M b).2
    have h3 : ¬ (Fin.natAdd M a).1 < M := by simp [Fin.natAdd]
    have h4 : ¬ (Fin.natAdd M b).1 < M := by simp [Fin.natAdd]
    rw [blockDiagMatrix_apply]
    simp only [h1, h2, ↓reduceDIte]
    rw [blockDiagMatrix_apply]
    simp only [Fin.val_castAdd, h3, h4, ↓reduceDIte]
    simp [Fin.natAdd]
  have hnr (a b : Fin M) :
      blockDiagMatrix (blockDiagMatrix X Z) Y
        (Fin.castAdd M (Fin.natAdd M a)) (Fin.natAdd (M + M) b) = 0 := by
    have h1 : (Fin.castAdd M (Fin.natAdd M a)).1 < M + M := (Fin.natAdd M a).2
    have h2 : ¬ (Fin.natAdd (M + M) b).1 < M + M := by simp [Fin.natAdd]
    rw [blockDiagMatrix_apply]
    simp only [h1, h2, ↓reduceDIte]
  have hrc (a b : Fin M) :
      blockDiagMatrix (blockDiagMatrix X Z) Y
        (Fin.natAdd (M + M) a) (Fin.castAdd M (Fin.castAdd M b)) = 0 := by
    have h1 : ¬ (Fin.natAdd (M + M) a).1 < M + M := by simp [Fin.natAdd]
    have h2 : (Fin.castAdd M (Fin.castAdd M b)).1 < M + M := (Fin.castAdd M b).2
    rw [blockDiagMatrix_apply]
    simp only [h1, h2, ↓reduceDIte]
  have hrn (a b : Fin M) :
      blockDiagMatrix (blockDiagMatrix X Z) Y
        (Fin.natAdd (M + M) a) (Fin.castAdd M (Fin.natAdd M b)) = 0 := by
    have h1 : ¬ (Fin.natAdd (M + M) a).1 < M + M := by simp [Fin.natAdd]
    have h2 : (Fin.castAdd M (Fin.natAdd M b)).1 < M + M := (Fin.natAdd M b).2
    rw [blockDiagMatrix_apply]
    simp only [h1, h2, ↓reduceDIte]
  have hrr (a b : Fin M) :
      blockDiagMatrix (blockDiagMatrix X Z) Y
        (Fin.natAdd (M + M) a) (Fin.natAdd (M + M) b) = Y a b := by
    have h1 : ¬ (Fin.natAdd (M + M) a).1 < M + M := by simp [Fin.natAdd]
    have h2 : ¬ (Fin.natAdd (M + M) b).1 < M + M := by simp [Fin.natAdd]
    rw [blockDiagMatrix_apply]
    simp only [h1, h2, ↓reduceDIte]
    simp [Fin.natAdd]
  refine Fin.addCases (fun i12 ↦ Fin.addCases (fun j12 ↦ ?_) (fun j3 ↦ ?_) j)
    (fun i3 ↦ Fin.addCases (fun j12 ↦ ?_) (fun j3 ↦ ?_) j) i
  · refine Fin.addCases (fun i1 ↦ Fin.addCases (fun j1 ↦ ?_) (fun j2 ↦ ?_) j12)
      (fun i2 ↦ Fin.addCases (fun j1 ↦ ?_) (fun j2 ↦ ?_) j12) i12
    · have h1 : (Fin.castAdd M (Fin.castAdd M i1)).1 < M + M := (Fin.castAdd M i1).2
      have h2 : (Fin.castAdd M (Fin.castAdd M j1)).1 < M + M := (Fin.castAdd M j1).2
      rw [hL1, hL1, hcc, blockDiagMatrix_apply]
      simp only [h1, h2, ↓reduceDIte]
      rw [blockDiagMatrix_apply]
      simp only [Fin.val_castAdd, i1.2, j1.2, ↓reduceDIte, Fin.eta]
    · have h1 : (Fin.castAdd M (Fin.castAdd M i1)).1 < M + M := (Fin.castAdd M i1).2
      have h2 : (Fin.castAdd M (Fin.natAdd M j2)).1 < M + M := (Fin.natAdd M j2).2
      have hne : ¬ (Fin.natAdd M j2).1 < M := by simp [Fin.natAdd]
      rw [hL1, hL2, hcr, blockDiagMatrix_apply]
      simp only [h1, h2, ↓reduceDIte]
      rw [blockDiagMatrix_apply]
      simp only [Fin.val_castAdd, i1.2, hne, ↓reduceDIte]
    · have h1 : (Fin.castAdd M (Fin.natAdd M i2)).1 < M + M := (Fin.natAdd M i2).2
      have h2 : (Fin.castAdd M (Fin.castAdd M j1)).1 < M + M := (Fin.castAdd M j1).2
      have hne : ¬ (Fin.natAdd M i2).1 < M := by simp [Fin.natAdd]
      rw [hL2, hL1, hrc, blockDiagMatrix_apply]
      simp only [h1, h2, ↓reduceDIte]
      rw [blockDiagMatrix_apply]
      simp only [Fin.val_castAdd, hne, j1.2, ↓reduceDIte]
    · have h1 : (Fin.castAdd M (Fin.natAdd M i2)).1 < M + M := (Fin.natAdd M i2).2
      have h2 : (Fin.castAdd M (Fin.natAdd M j2)).1 < M + M := (Fin.natAdd M j2).2
      have hne1 : ¬ (Fin.natAdd M i2).1 < M := by simp [Fin.natAdd]
      have hne2 : ¬ (Fin.natAdd M j2).1 < M := by simp [Fin.natAdd]
      rw [hL2, hL2, hrr, blockDiagMatrix_apply]
      simp only [h1, h2, ↓reduceDIte]
      rw [blockDiagMatrix_apply]
      simp only [Fin.val_castAdd, hne1, hne2, ↓reduceDIte]
      simp [Fin.natAdd]
  · refine Fin.addCases (fun i1 ↦ ?_) (fun i2 ↦ ?_) i12
    · have h1 : (Fin.castAdd M (Fin.castAdd M i1)).1 < M + M := (Fin.castAdd M i1).2
      have hne : ¬ (Fin.natAdd (M + M) j3).1 < M + M := by simp [Fin.natAdd]
      rw [hL1, hR, hcn, blockDiagMatrix_apply]
      simp only [h1, hne, ↓reduceDIte]
    · have h1 : (Fin.castAdd M (Fin.natAdd M i2)).1 < M + M := (Fin.natAdd M i2).2
      have hne : ¬ (Fin.natAdd (M + M) j3).1 < M + M := by simp [Fin.natAdd]
      rw [hL2, hR, hrn, blockDiagMatrix_apply]
      simp only [h1, hne, ↓reduceDIte]
  · refine Fin.addCases (fun j1 ↦ ?_) (fun j2 ↦ ?_) j12
    · have h2 : (Fin.castAdd M (Fin.castAdd M j1)).1 < M + M := (Fin.castAdd M j1).2
      have hne : ¬ (Fin.natAdd (M + M) i3).1 < M + M := by simp [Fin.natAdd]
      rw [hR, hL1, hnc, blockDiagMatrix_apply]
      simp only [hne, h2, ↓reduceDIte]
    · have h2 : (Fin.castAdd M (Fin.natAdd M j2)).1 < M + M := (Fin.natAdd M j2).2
      have hne : ¬ (Fin.natAdd (M + M) i3).1 < M + M := by simp [Fin.natAdd]
      rw [hR, hL2, hnr, blockDiagMatrix_apply]
      simp only [hne, h2, ↓reduceDIte]
  · have hne1 : ¬ (Fin.natAdd (M + M) i3).1 < M + M := by simp [Fin.natAdd]
    have hne2 : ¬ (Fin.natAdd (M + M) j3).1 < M + M := by simp [Fin.natAdd]
    rw [hR, hR, hnn, blockDiagMatrix_apply]
    simp only [hne1, hne2, ↓reduceDIte]
    simp [Fin.natAdd]

private lemma combine_three_blocks_step_add_right {M_F : ℕ}
    {x₁ x₂ x₃ c_F : CStarMatrix (Fin M_F) (Fin M_F) E}
    (hx₂_nn : 0 ≤ x₂) (hx₃_nn : 0 ≤ x₃)
    (hstep_a : CStarAlgebra.CuntzSubequiv x₁ (x₂ + x₃))
    (hr_sub : CStarAlgebra.CuntzSubequiv x₃ c_F) :
    CStarAlgebra.CuntzSubequiv (padToMatrix (M_F + M_F) x₁) (blockDiagMatrix x₂ c_F) := by
  have ha_pad :
      CStarAlgebra.CuntzSubequiv (padToMatrix (M_F + M_F) x₁) (padToMatrix (M_F + M_F) (x₂ + x₃)) :=
    padToMatrix_cuntzSubequiv (Nat.le_add_right M_F M_F) hstep_a
  have hsum_bd :
      CStarAlgebra.CuntzSubequiv (padToMatrix (M_F + M_F) (x₂ + x₃)) (blockDiagMatrix x₂ x₃) :=
    padToMatrix_add_block_cuntzSubequiv_blockDiagMatrix hx₂_nn hx₃_nn
  have hbd_sub :
      CStarAlgebra.CuntzSubequiv (blockDiagMatrix x₂ x₃) (blockDiagMatrix x₂ c_F) :=
    blockDiagMatrix_cuntzSubequiv (CStarAlgebra.CuntzSubequiv.refl hx₂_nn) hr_sub
  exact ha_pad.trans (hsum_bd.trans hbd_sub)

private lemma combine_three_blocks_step {M_F : ℕ}
    {x₁ x₂ x₃ y₁ y₂ c_F : CStarMatrix (Fin M_F) (Fin M_F) E}
    (hx₂_nn : 0 ≤ x₂) (hx₃_nn : 0 ≤ x₃) (hy₁_nn : 0 ≤ y₁) (hy₂_nn : 0 ≤ y₂) (hc_F_nn : 0 ≤ c_F)
    (hstep_a : CStarAlgebra.CuntzSubequiv x₁ (x₂ + x₃))
    (hstep_b : CStarAlgebra.CuntzSubequiv x₂ (y₁ + y₂))
    (hr_sub : CStarAlgebra.CuntzSubequiv x₃ c_F) :
    CStarAlgebra.CuntzSubequiv
      (padToMatrix ((M_F + M_F) + M_F) x₁)
      (blockDiagMatrix (blockDiagMatrix y₁ c_F) y₂) := by
  have hb1 : CStarAlgebra.CuntzSubequiv (padToMatrix (M_F + M_F) x₁) (blockDiagMatrix x₂ c_F) :=
    combine_three_blocks_step_add_right hx₂_nn hx₃_nn hstep_a hr_sub
  have hb2_0 :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix ((M_F + M_F) + M_F) x₁)
        (padToMatrix ((M_F + M_F) + M_F) (blockDiagMatrix x₂ c_F)) := by
    have h := padToMatrix_cuntzSubequiv (Nat.le_add_right (M_F + M_F) M_F) hb1
    rwa [padToMatrix_padToMatrix (Nat.le_add_right M_F M_F) x₁] at h
  have hpad_id : padToMatrix M_F c_F = c_F := by
    ext i j
    rw [padToMatrix_apply]
    simp only [i.2, j.2, ↓reduceDIte, Fin.eta]
  have hb2_perm :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix ((M_F + M_F) + M_F) (blockDiagMatrix x₂ c_F))
        (blockDiagMatrix (padToMatrix (M_F + M_F) x₂) c_F) := by
    have h := (padToMatrix_blockDiagMatrix_cuntzEquiv
      (Nat.le_add_right M_F M_F) (le_refl M_F) hx₂_nn hc_F_nn).1
    rwa [hpad_id] at h
  have hb3 : CStarAlgebra.CuntzSubequiv (padToMatrix (M_F + M_F) x₂) (blockDiagMatrix y₁ y₂) :=
    combine_three_blocks_step_add_right hy₁_nn hy₂_nn hstep_b
      (CStarAlgebra.CuntzSubequiv.refl hy₂_nn)
  have hb4 :
      CStarAlgebra.CuntzSubequiv
        (blockDiagMatrix (padToMatrix (M_F + M_F) x₂) c_F)
        (blockDiagMatrix (blockDiagMatrix y₁ y₂) c_F) :=
    blockDiagMatrix_cuntzSubequiv hb3 (CStarAlgebra.CuntzSubequiv.refl hc_F_nn)
  have hb5 :
      CStarAlgebra.CuntzSubequiv
        (blockDiagMatrix (blockDiagMatrix y₁ y₂) c_F)
        (blockDiagMatrix (blockDiagMatrix y₁ c_F) y₂) :=
    blockDiagMatrix_swap_right hy₁_nn hy₂_nn hc_F_nn
  exact hb2_0.trans (hb2_perm.trans (hb4.trans hb5))

end MatrixSubalgebraAndBlocks

section OpaqueSubalgebraAD

lemma subalgebra_almostDivisible_cutDown34 {E : Type u} [NonUnitalCStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] (Ω : NonUnitalCStarClass.{u}) {m k : ℕ}
    (hΩ_ad : ∀ (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      Ω B → IsAlmostDivisible B m)
    (D : NonUnitalStarSubalgebra ℂ E) [IsClosed (D : Set E)] (hD_Ω : Ω D)
    {x : E} (hx_mem : x ∈ D) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (b_size : ℕ) (_ : 1 ≤ b_size) (b_E : CStarMatrix (Fin b_size) (Fin b_size) E),
      0 ≤ b_E ∧
      CStarAlgebra.CuntzSubequiv
        (padToMatrix (max (k * b_size) 1) (repeatBlockMatrix k b_E))
        (padToMatrix (max (k * b_size) 1)
          (StabilizedPos.ofOne (CStarAlgebra.cutDown_nonneg (3 * ε₀) x)).mat) ∧
      CStarAlgebra.CuntzSubequiv
        (padToMatrix (max 1 ((k + 1) * (m + 1) * b_size))
          (StabilizedPos.ofOne (CStarAlgebra.cutDown_nonneg (4 * ε₀) x)).mat)
        (padToMatrix (max 1 ((k + 1) * (m + 1) * b_size))
          (repeatBlockMatrix ((k + 1) * (m + 1)) b_E)) := by
  let rkm := (k + 1) * (m + 1)
  let xD : D := ⟨x, hx_mem⟩
  obtain ⟨b, hb_k, hb_km⟩ :=
    hΩ_ad D hD_Ω (StabilizedPos.ofOne (CStarAlgebra.cutDown_nonneg (3 * ε₀) xD)) k ε₀ hε₀
  simp only [StabilizedPos.ofOne_size] at hb_k hb_km
  have h4_eq : CStarAlgebra.cutDown ε₀ (CStarAlgebra.cutDown (3 * ε₀) xD) =
      CStarAlgebra.cutDown (4 * ε₀) xD := by
    rw [CStarAlgebra.cutDown_cutDown xD (by positivity) hε₀.le]
    congr 1; ring
  let ι : D →⋆ₙₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) D :=
    { toFun := fun z ↦ CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ z)
      map_mul' := fun z₁ z₂ ↦ by ext i j; simp [CStarMatrix.mul_apply]
      map_add' := fun z₁ z₂ ↦ by ext i j; simp
      map_zero' := by ext i j; simp
      map_smul' := fun c z ↦ by ext i j; simp
      map_star' := fun z ↦ by ext i j; simp [CStarMatrix.star_apply] }
  have hcont : Continuous ι :=
    AddMonoidHomClass.continuous_of_bound ι 1 fun z ↦ by
      rw [one_mul]
      refine CStarMatrix.norm_le_of_forall_inner_le (C := ‖z‖₊)
        (fun (v w : C⋆ᵐᵒᵈ(D, Fin 1 → D)) ↦ ?_)
      have happly : CStarMatrix.toCLM (ι z) v 0 = v 0 * z := by
        simp [CStarMatrix.toCLM_apply_eq_sum, ι]
      have hsum : Inner.inner (D : Type u) w (CStarMatrix.toCLM (ι z) v) =
          Inner.inner (D : Type u) (w 0) (v 0 * z) := by
        rw [WithCStarModule.pi_inner]
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, happly]
      rw [hsum]
      have hcs : ‖Inner.inner (D : Type u) (w 0) (v 0 * z)‖ ≤ ‖w 0‖ * ‖v 0 * z‖ :=
        CStarModule.norm_inner_le (E := D) (x := w 0) (y := v 0 * z)
      calc ‖Inner.inner (D : Type u) (w 0) (v 0 * z)‖
          ≤ ‖w 0‖ * ‖v 0 * z‖ := hcs
        _ ≤ ‖w 0‖ * (‖v 0‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ ‖w‖ * (‖v‖ * ‖z‖) := by
            gcongr
            · exact WithCStarModule.norm_apply_le_norm w 0
            · exact WithCStarModule.norm_apply_le_norm v 0
        _ = ((‖z‖₊ : ℝ≥0) : ℝ) * ‖v‖ * ‖w‖ := by
            simp only [coe_nnNorm]; ring
  let y₃ : D := CStarAlgebra.cutDown (3 * ε₀) xD
  have hy₃_sa : IsSelfAdjoint y₃ := (CStarAlgebra.cutDown_nonneg (3 * ε₀) xD).isSelfAdjoint
  have hιy₃_sa : IsSelfAdjoint (ι y₃) :=
    (StabilizedPos.ofOne (CStarAlgebra.cutDown_nonneg (3 * ε₀) xD)).nonneg.isSelfAdjoint
  have hmap := ι.map_cfcₙ (CStarAlgebra.cutFun ε₀) y₃
    (CStarAlgebra.continuous_cutFun ε₀).continuousOn
    (CStarAlgebra.cutFun_zero_of_nonneg hε₀.le) hcont hy₃_sa hιy₃_sa
  rw [← CStarAlgebra.cutDown_def, ← CStarAlgebra.cutDown_def] at hmap
  have hkm' :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix (max 1 (rkm * b.size))
          (StabilizedPos.ofOne (CStarAlgebra.cutDown_nonneg (4 * ε₀) xD)).mat)
        (padToMatrix (max 1 (rkm * b.size)) (repeatBlockMatrix rkm b.mat)) := by
    change CStarAlgebra.CuntzSubequiv
      (padToMatrix (max 1 (rkm * b.size)) (ι (CStarAlgebra.cutDown (4 * ε₀) xD)))
      (padToMatrix (max 1 (rkm * b.size)) (repeatBlockMatrix rkm b.mat))
    change CStarAlgebra.CuntzSubequiv
      (padToMatrix (max 1 (rkm * b.size)) (CStarAlgebra.cutDown ε₀ (ι y₃)))
      (padToMatrix (max 1 (rkm * b.size)) (repeatBlockMatrix rkm b.mat)) at hb_km
    rw [← h4_eq, hmap]
    exact hb_km
  let b_E : CStarMatrix (Fin b.size) (Fin b.size) E := mapMatrixSubalgebraHom D b.size b.mat
  have hb_E_nn : 0 ≤ b_E := mapMatrixSubalgebraHom_nonneg D b.nonneg
  refine ⟨b.size, b.size_pos, b_E, hb_E_nn, ?_, ?_⟩
  · have h := mapMatrixSubalgebraHom_cuntzSubequiv D hb_k
    have hL :
        mapMatrixSubalgebraHom D (max (k * b.size) 1)
          (padToMatrix (max (k * b.size) 1) (repeatBlockMatrix k b.mat)) =
        padToMatrix (max (k * b.size) 1) (repeatBlockMatrix k b_E) := by
      rw [mapMatrixSubalgebraHom_padToMatrix, mapMatrixSubalgebraHom_repeatBlockMatrix]
    have hR :
        mapMatrixSubalgebraHom D (max (k * b.size) 1)
          (padToMatrix (max (k * b.size) 1)
            (StabilizedPos.ofOne (CStarAlgebra.cutDown_nonneg (3 * ε₀) xD)).mat) =
        padToMatrix (max (k * b.size) 1)
          (StabilizedPos.ofOne (CStarAlgebra.cutDown_nonneg (3 * ε₀) x)).mat := by
      ext i j
      rw [mapMatrixSubalgebraHom_apply, padToMatrix_apply, padToMatrix_apply]
      have hs1 : (StabilizedPos.ofOne (CStarAlgebra.cutDown_nonneg (3 * ε₀) xD)).size = 1 := rfl
      have hs2 : (StabilizedPos.ofOne (CStarAlgebra.cutDown_nonneg (3 * ε₀) x)).size = 1 := rfl
      by_cases hi : i.1 < 1 <;> by_cases hj : j.1 < 1
      · simp only [hs1, hs2, hi, hj, ↓reduceDIte]
        exact coe_cutDown_subalgebra D xD (by positivity)
      · simp only [hs1, hs2, hi, hj, ↓reduceDIte]; rfl
      · simp only [hs1, hs2, hi, ↓reduceDIte]; rfl
      · simp only [hs1, hs2, hi, ↓reduceDIte]; rfl
    change CStarAlgebra.CuntzSubequiv
      (mapMatrixSubalgebraHom D (max (k * b.size) 1)
        (padToMatrix (max (k * b.size) 1) (repeatBlockMatrix k b.mat)))
      (mapMatrixSubalgebraHom D (max (k * b.size) 1)
        (padToMatrix (max (k * b.size) 1)
          (StabilizedPos.ofOne (CStarAlgebra.cutDown_nonneg (3 * ε₀) xD)).mat)) at h
    rw [hL, hR] at h
    exact h
  · have h := mapMatrixSubalgebraHom_cuntzSubequiv D hkm'
    have hL :
        mapMatrixSubalgebraHom D (max 1 (rkm * b.size))
          (padToMatrix (max 1 (rkm * b.size))
            (StabilizedPos.ofOne (CStarAlgebra.cutDown_nonneg (4 * ε₀) xD)).mat) =
        padToMatrix (max 1 (rkm * b.size))
          (StabilizedPos.ofOne (CStarAlgebra.cutDown_nonneg (4 * ε₀) x)).mat := by
      ext i j
      rw [mapMatrixSubalgebraHom_apply, padToMatrix_apply, padToMatrix_apply]
      have hs1 : (StabilizedPos.ofOne (CStarAlgebra.cutDown_nonneg (4 * ε₀) xD)).size = 1 := rfl
      have hs2 : (StabilizedPos.ofOne (CStarAlgebra.cutDown_nonneg (4 * ε₀) x)).size = 1 := rfl
      by_cases hi : i.1 < 1 <;> by_cases hj : j.1 < 1
      · simp only [hs1, hs2, hi, hj, ↓reduceDIte]
        exact coe_cutDown_subalgebra D xD (by positivity)
      · simp only [hs1, hs2, hi, hj, ↓reduceDIte]; rfl
      · simp only [hs1, hs2, hi, ↓reduceDIte]; rfl
      · simp only [hs1, hs2, hi, ↓reduceDIte]; rfl
    have hR :
        mapMatrixSubalgebraHom D (max 1 (rkm * b.size))
          (padToMatrix (max 1 (rkm * b.size)) (repeatBlockMatrix rkm b.mat)) =
        padToMatrix (max 1 (rkm * b.size)) (repeatBlockMatrix rkm b_E) := by
      rw [mapMatrixSubalgebraHom_padToMatrix, mapMatrixSubalgebraHom_repeatBlockMatrix]
    change CStarAlgebra.CuntzSubequiv
      (mapMatrixSubalgebraHom D (max 1 (rkm * b.size))
        (padToMatrix (max 1 (rkm * b.size))
          (StabilizedPos.ofOne (CStarAlgebra.cutDown_nonneg (4 * ε₀) xD)).mat))
      (mapMatrixSubalgebraHom D (max 1 (rkm * b.size))
        (padToMatrix (max 1 (rkm * b.size)) (repeatBlockMatrix rkm b.mat))) at h
    rw [hL, hR] at h
    exact h

end OpaqueSubalgebraAD

section SecondSplitAndCombine

private lemma second_split_right_ad {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (Ω : NonUnitalCStarClass.{u}) {m k M_F : ℕ}
    (hΩ_ad : ∀ (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      Ω B → IsAlmostDivisible B m)
    (D : NonUnitalStarSubalgebra ℂ (CStarMatrix (Fin M_F) (Fin M_F) A))
    [IsClosed (D : Set (CStarMatrix (Fin M_F) (Fin M_F) A))]
    (hD_Ω : Ω D) {a'''_pos : CStarMatrix (Fin M_F) (Fin M_F) A} (ha'''_mem : a'''_pos ∈ D)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (b_right_size : ℕ) (_ : 1 ≤ b_right_size)
      (b_right_A : CStarMatrix (Fin (b_right_size * M_F)) (Fin (b_right_size * M_F)) A),
      0 ≤ b_right_A ∧
      CStarAlgebra.CuntzSubequiv
        (padToMatrix (max (k * b_right_size) 1 * M_F) (repeatBlockMatrix k b_right_A))
        (padToMatrix (max (k * b_right_size) 1 * M_F)
          (CStarAlgebra.cutDown (3 * ε₀) a'''_pos)) ∧
      CStarAlgebra.CuntzSubequiv
        (padToMatrix (max 1 ((k + 1) * (m + 1) * b_right_size) * M_F)
          (CStarAlgebra.cutDown (4 * ε₀) a'''_pos))
        (padToMatrix (max 1 ((k + 1) * (m + 1) * b_right_size) * M_F)
          (repeatBlockMatrix ((k + 1) * (m + 1)) b_right_A)) := by
  let rkm := (k + 1) * (m + 1)
  obtain ⟨b_size, hb_pos, b_F, hb_F_nn, hb_k, hb_km⟩ :=
    subalgebra_almostDivisible_cutDown34 Ω hΩ_ad D hD_Ω ha'''_mem hε₀
  let b_right_A : CStarMatrix (Fin (b_size * M_F)) (Fin (b_size * M_F)) A :=
    flattenEquiv b_size M_F b_F
  have hb_right_A_nn : 0 ≤ b_right_A := flattenEquiv_nonneg hb_F_nn
  refine ⟨b_size, hb_pos, b_right_A, hb_right_A_nn, ?_, ?_⟩
  · have h1 := flattenEquiv_cuntzSubequiv (n := M_F) (k := max (k * b_size) 1) hb_k
    rw [flattenEquiv_padToMatrix, flattenEquiv_padToMatrix_ofOne] at h1
    have hperm := padToMatrix_cuntzSubequiv
      (Nat.mul_le_mul_right M_F (le_max_left (k * b_size) 1))
      (flattenEquiv_repeatBlockMatrix_cuntzEquiv (k := k) (N := b_size) (n := M_F) hb_F_nn).2
    have hreidx := padToMatrix_reindexMatrix_cuntzEquiv
      (Nat.mul_le_mul_right M_F (le_max_left (k * b_size) 1))
      (show k * (b_size * M_F) ≤ max (k * b_size) 1 * M_F by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right M_F (le_max_left (k * b_size) 1))
      (finCongr (Nat.mul_assoc k b_size M_F))
      (repeatBlockMatrix_nonneg k hb_right_A_nn)
    exact hreidx.2.trans (hperm.trans h1)
  · have h1 := flattenEquiv_cuntzSubequiv (n := M_F) (k := max 1 (rkm * b_size)) hb_km
    rw [flattenEquiv_padToMatrix_ofOne, flattenEquiv_padToMatrix] at h1
    have hperm_r := padToMatrix_cuntzSubequiv
      (Nat.mul_le_mul_right M_F (le_max_right 1 (rkm * b_size)))
      (flattenEquiv_repeatBlockMatrix_cuntzEquiv (k := rkm) (N := b_size) (n := M_F) hb_F_nn).1
    have hreidx_r := padToMatrix_reindexMatrix_cuntzEquiv
      (Nat.mul_le_mul_right M_F (le_max_right 1 (rkm * b_size)))
      (show rkm * (b_size * M_F) ≤ max 1 (rkm * b_size) * M_F by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right M_F (le_max_right 1 (rkm * b_size)))
      (finCongr (Nat.mul_assoc rkm b_size M_F))
      (repeatBlockMatrix_nonneg rkm hb_right_A_nn)
    exact h1.trans (hperm_r.trans hreidx_r.1)

private lemma combine_first_ineq_step {E : Type u} [NonUnitalCStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {k N_left b_right_size N_c n : ℕ}
    (hn : 1 ≤ n) (hN_c : 1 ≤ N_c)
    {b_left_A : CStarMatrix (Fin (N_left * n)) (Fin (N_left * n)) E}
    {b_right_A : CStarMatrix (Fin (b_right_size * (N_c * n))) (Fin (b_right_size * (N_c * n))) E}
    {a₀ : CStarMatrix (Fin n) (Fin n) E}
    (hb_left_A_nn : 0 ≤ b_left_A) (hb_right_A_nn : 0 ≤ b_right_A) (ha₀_nn : 0 ≤ a₀)
    (hleft_k_A : CStarAlgebra.CuntzSubequiv
      (padToMatrix (max (k * N_left) 1 * n) (repeatBlockMatrix k b_left_A))
      (padToMatrix (max (k * N_left) 1 * n) a₀))
    (hright_a : CStarAlgebra.CuntzSubequiv
      (padToMatrix (max (k * b_right_size) 1 * (N_c * n)) (repeatBlockMatrix k b_right_A))
      (padToMatrix (max (k * b_right_size) 1 * (N_c * n)) a₀)) :
    let b_size := N_left * n + b_right_size * (N_c * n)
    let N₁ := max (k * b_size) (2 * n)
    CStarAlgebra.CuntzSubequiv
      (padToMatrix N₁ (repeatBlockMatrix k (blockDiagMatrix b_left_A b_right_A)))
      (padToMatrix N₁ (repeatBlockMatrix 2 a₀)) := by
  let M_F := N_c * n
  have hM_F_le : n ≤ M_F := Nat.le_mul_of_pos_left n hN_c
  let M₁_l := max (k * N_left) 1
  let M₁_r := max (k * b_right_size) 1
  let b_size := N_left * n + b_right_size * M_F
  let S₁ := M₁_l * n + M₁_r * M_F
  have hk_b_le : k * b_size ≤ S₁ := by
    calc k * b_size = (k * N_left) * n + (k * b_right_size) * M_F := by dsimp [b_size]; ring
      _ ≤ M₁_l * n + M₁_r * M_F :=
          Nat.add_le_add (Nat.mul_le_mul_right n (le_max_left _ _))
            (Nat.mul_le_mul_right M_F (le_max_left _ _))
  have hk_b_sum : k * (N_left * n) + k * (b_right_size * M_F) ≤ S₁ := by
    calc k * (N_left * n) + k * (b_right_size * M_F)
        = (k * N_left) * n + (k * b_right_size) * M_F := by ring
      _ ≤ M₁_l * n + M₁_r * M_F :=
          Nat.add_le_add (Nat.mul_le_mul_right n (le_max_left _ _))
            (Nat.mul_le_mul_right M_F (le_max_left _ _))
  have h2a_le : 2 * n ≤ S₁ := by
    have h1 : n ≤ M₁_l * n := by simpa using Nat.mul_le_mul_right n (le_max_right (k * N_left) 1)
    have h2 : n ≤ M₁_r * M_F := by
      calc n = 1 * n := by ring
        _ ≤ M₁_r * M_F := Nat.mul_le_mul (le_max_right _ _) hM_F_le
    omega
  have hkl_le : k * (N_left * n) ≤ M₁_l * n := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right n (le_max_left (k * N_left) 1)
  have hkr_le : k * (b_right_size * M_F) ≤ M₁_r * M_F := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right M_F (le_max_left (k * b_right_size) 1)
  have hperm := padToMatrix_cuntzSubequiv hk_b_le
    (repeatBlockMatrix_blockDiagMatrix_cuntzEquiv k (N_left * n) (b_right_size * M_F)
      hb_left_A_nn hb_right_A_nn).1
  have hbd1 := (padToMatrix_blockDiagMatrix_cuntzEquiv hkl_le hkr_le
    (repeatBlockMatrix_nonneg k hb_left_A_nn) (repeatBlockMatrix_nonneg k hb_right_A_nn)).1
  have hM₁l_n : n ≤ M₁_l * n := by
    simpa using Nat.mul_le_mul_right n (le_max_right (k * N_left) 1)
  have hM₁r_MF : M_F ≤ M₁_r * M_F := by
    simpa using Nat.mul_le_mul_right M_F (le_max_right (k * b_right_size) 1)
  have hbd2 :=
    (padToMatrix_blockDiagMatrix_cuntzEquiv hM₁l_n (hM_F_le.trans hM₁r_MF) ha₀_nn ha₀_nn).2
  have hreidx2 := padToMatrix_reindexMatrix_cuntzEquiv
    (m₁ := 2 * n) (m₂ := n + n) (M := S₁) h2a_le (by omega)
    (finCongr (Nat.two_mul n)) (blockDiagMatrix_nonneg ha₀_nn ha₀_nn)
  rw [← repeatBlockMatrix_two_eq_blockDiag hn a₀] at hreidx2
  have hbd_clean :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix S₁
          (blockDiagMatrix (repeatBlockMatrix k b_left_A) (repeatBlockMatrix k b_right_A)))
        (blockDiagMatrix
          (padToMatrix (M₁_l * n) (repeatBlockMatrix k b_left_A))
          (padToMatrix (M₁_r * M_F) (repeatBlockMatrix k b_right_A))) := hbd1
  have hreidx_top :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix S₁
          (reindexMatrix (finCongr (Nat.mul_add k (N_left * n) (b_right_size * M_F)))
            (blockDiagMatrix (repeatBlockMatrix k b_left_A) (repeatBlockMatrix k b_right_A))))
        (padToMatrix S₁
          (blockDiagMatrix (repeatBlockMatrix k b_left_A) (repeatBlockMatrix k b_right_A))) :=
    (padToMatrix_reindexMatrix_cuntzEquiv hk_b_le hk_b_sum
      (finCongr (Nat.mul_add k (N_left * n) (b_right_size * M_F)))
      (blockDiagMatrix_nonneg (repeatBlockMatrix_nonneg k hb_left_A_nn)
        (repeatBlockMatrix_nonneg k hb_right_A_nn))).1
  have hstep1 :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix S₁ (repeatBlockMatrix k (blockDiagMatrix b_left_A b_right_A)))
        (padToMatrix S₁ (repeatBlockMatrix 2 a₀)) :=
    hperm.trans (hreidx_top.trans (hbd_clean.trans
      ((blockDiagMatrix_cuntzSubequiv hleft_k_A hright_a).trans (hbd2.trans hreidx2.2))))
  exact stabCuntzSubequiv_change_pad hk_b_le h2a_le (le_max_left _ _) (le_max_right _ _) hstep1

private lemma combine_second_ineq_step {E : Type u} [NonUnitalCStarAlgebra E] [PartialOrder E]
    [StarOrderedRing E] {k m N_left b_right_size N_c n : ℕ} {ε ε₀ ε_left : ℝ}
    (hε₀ : 0 < ε₀) (h20ε₀ : 20 * ε₀ = ε) (hε_left : 0 < ε_left)
    (hε_sum : ε_left + 8 * ε₀ < 20 * ε₀)
    (hN_c : 1 ≤ N_c)
    {a₀ a'_pos : CStarMatrix (Fin n) (Fin n) E}
    {a'''_pos r_F c_F : CStarMatrix (Fin (N_c * n)) (Fin (N_c * n)) E}
    {b_left_A : CStarMatrix (Fin (N_left * n)) (Fin (N_left * n)) E}
    {b_right_A : CStarMatrix (Fin (b_right_size * (N_c * n))) (Fin (b_right_size * (N_c * n))) E}
    (ha₀_nn : 0 ≤ a₀) (ha'_pos_nn : 0 ≤ a'_pos) (ha'''_nn : 0 ≤ a'''_pos)
    (hr_F_nn : 0 ≤ r_F) (hc_F_nn : 0 ≤ c_F)
    (hb_left_A_nn : 0 ≤ b_left_A) (hb_right_A_nn : 0 ≤ b_right_A)
    (ha₀_tot : ‖padToMatrix (N_c * n) a₀ - (padToMatrix (N_c * n) a'_pos + a'''_pos + r_F)‖ <
      3 * ε₀)
    (hr_sub : CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε₀ r_F) c_F)
    (hleft_km_A : CStarAlgebra.CuntzSubequiv
      (padToMatrix (max (1 + N_c) ((k + 1) * (m + 1) * N_left) * n)
        (blockDiagMatrix (CStarAlgebra.cutDown ε_left a'_pos) c_F))
      (padToMatrix (max (1 + N_c) ((k + 1) * (m + 1) * N_left) * n)
        (repeatBlockMatrix ((k + 1) * (m + 1)) b_left_A)))
    (hright_km_A : CStarAlgebra.CuntzSubequiv
      (padToMatrix (max 1 ((k + 1) * (m + 1) * b_right_size) * (N_c * n))
        (CStarAlgebra.cutDown (4 * ε₀) a'''_pos))
      (padToMatrix (max 1 ((k + 1) * (m + 1) * b_right_size) * (N_c * n))
        (repeatBlockMatrix ((k + 1) * (m + 1)) b_right_A))) :
    let rkm := (k + 1) * (m + 1)
    let b_size := N_left * n + b_right_size * (N_c * n)
    let N₂ := max n (rkm * b_size)
    CStarAlgebra.CuntzSubequiv (padToMatrix N₂ (CStarAlgebra.cutDown ε a₀))
      (padToMatrix N₂ (repeatBlockMatrix rkm (blockDiagMatrix b_left_A b_right_A))) := by
  let M_F := N_c * n
  have hM_F_le : n ≤ M_F := Nat.le_mul_of_pos_left n hN_c
  let rkm := (k + 1) * (m + 1)
  let M₂_l := max (1 + N_c) (rkm * N_left)
  let M₂_r := max 1 (rkm * b_right_size)
  let b_size := N_left * n + b_right_size * M_F
  let S₂ := M₂_l * n + M₂_r * M_F
  let a₀_F := padToMatrix M_F a₀
  let a'_F := padToMatrix M_F a'_pos
  have ha₀_F_nn : 0 ≤ a₀_F := padToMatrix_nonneg hM_F_le ha₀_nn
  have ha'_F_nn : 0 ≤ a'_F := padToMatrix_nonneg hM_F_le ha'_pos_nn
  let η : ℝ := (20 * ε₀ - (ε_left + 8 * ε₀)) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hstep_a :
      CStarAlgebra.CuntzSubequiv (CStarAlgebra.cutDown ε a₀_F)
        (CStarAlgebra.cutDown (ε_left + 4 * ε₀ + η) (a'_F + a'''_pos) +
          CStarAlgebra.cutDown ε₀ r_F) := by
    rw [← h20ε₀]
    have ha₀_tot' : ‖a₀_F - ((a'_F + a'''_pos) + r_F)‖ < 3 * ε₀ := by
      simpa only [a₀_F, a'_F, add_assoc] using ha₀_tot
    exact cuntzSubequiv_cutDown_add_of_norm_sub_lt ha₀_F_nn
      (add_nonneg ha'_F_nn ha'''_nn) hr_F_nn (by positivity) hε₀.le (by positivity)
      ha₀_tot' (by dsimp [η]; linarith)
  have hstep_b :
      CStarAlgebra.CuntzSubequiv
        (CStarAlgebra.cutDown (ε_left + 4 * ε₀ + η) (a'_F + a'''_pos))
        (CStarAlgebra.cutDown ε_left a'_F + CStarAlgebra.cutDown (4 * ε₀) a'''_pos) :=
    cuntzSubequiv_cutDown_add_of_norm_sub_lt (add_nonneg ha'_F_nn ha'''_nn) ha'_F_nn ha'''_nn
      hε_left.le (by positivity) (half_pos hη) (by rw [sub_self, norm_zero]; positivity)
      (by linarith)
  have h3blocks :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix ((M_F + M_F) + M_F) (CStarAlgebra.cutDown ε a₀_F))
        (blockDiagMatrix
          (blockDiagMatrix (CStarAlgebra.cutDown ε_left a'_F) c_F)
          (CStarAlgebra.cutDown (4 * ε₀) a'''_pos)) :=
    combine_three_blocks_step (CStarAlgebra.cutDown_nonneg _ _) (CStarAlgebra.cutDown_nonneg _ _)
      (CStarAlgebra.cutDown_nonneg _ _) (CStarAlgebra.cutDown_nonneg _ _) hc_F_nn
      hstep_a hstep_b hr_sub
  have hleft_pad_eq :
      blockDiagMatrix (CStarAlgebra.cutDown ε_left a'_F) c_F =
        blockDiagMatrix (padToMatrix M_F (CStarAlgebra.cutDown ε_left a'_pos)) c_F := by
    dsimp [a'_F]; rw [padToMatrix_cutDown hM_F_le hε_left.le a'_pos ha'_pos_nn.isSelfAdjoint]
  have hleft_size : (1 + N_c) * n ≤ M₂_l * n :=
    Nat.mul_le_mul_right n (le_max_left (1 + N_c) (rkm * N_left))
  have h1MF_le : n + M_F ≤ M₂_l * n := by
    have h1 : n + M_F = (1 + N_c) * n := by dsimp [M_F]; ring
    rw [h1]; exact hleft_size
  have h2MF_le : M_F + M_F ≤ M₂_l * n + M_F := Nat.add_le_add_right
    (le_trans (Nat.le_add_left M_F n) h1MF_le) M_F
  have hright_size : M_F ≤ M₂_r * M_F := by
    have h1 : 1 ≤ M₂_r := le_max_left 1 (rkm * b_right_size)
    calc M_F = 1 * M_F := (one_mul M_F).symm
      _ ≤ M₂_r * M_F := Nat.mul_le_mul_right M_F h1
  have ha₀_cut_eq :
      CStarAlgebra.cutDown ε a₀_F = padToMatrix M_F (CStarAlgebra.cutDown ε a₀) :=
    padToMatrix_cutDown hM_F_le (by rw [← h20ε₀]; positivity) a₀ ha₀_nn.isSelfAdjoint
  let L₂ := M₂_l * n + M_F
  let S₂' := L₂ + M₂_r * M_F
  have hp1 := padToMatrix_cuntzSubequiv (Nat.add_le_add h2MF_le hright_size) h3blocks
  rw [padToMatrix_padToMatrix (by omega : M_F ≤ (M_F + M_F) + M_F), ha₀_cut_eq,
    padToMatrix_padToMatrix hM_F_le] at hp1
  have hp2 := (padToMatrix_blockDiagMatrix_cuntzEquiv h2MF_le hright_size
    (blockDiagMatrix_nonneg (CStarAlgebra.cutDown_nonneg ε_left a'_F) hc_F_nn)
    (CStarAlgebra.cutDown_nonneg (4 * ε₀) a'''_pos)).1
  have hleft_tot :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix L₂ (blockDiagMatrix (CStarAlgebra.cutDown ε_left a'_F) c_F))
        (padToMatrix L₂ (repeatBlockMatrix rkm b_left_A)) := by
    rw [hleft_pad_eq]
    have hbd_eq := (padToMatrix_blockDiagMatrix_cuntzEquiv
      hM_F_le (le_refl M_F) (CStarAlgebra.cutDown_nonneg ε_left a'_pos) hc_F_nn).2
    have hpad_c : padToMatrix M_F c_F = c_F := by
      ext i j
      have hi : i.1 < N_c * n := i.2
      have hj : j.1 < N_c * n := j.2
      rw [padToMatrix_apply]
      simp only [hi, hj, ↓reduceDIte, Fin.eta]
    rw [hpad_c] at hbd_eq
    have h1M_le : n + M_F ≤ M_F + M_F := Nat.add_le_add_right hM_F_le M_F
    have hpad_l :
        padToMatrix L₂
          (padToMatrix (M_F + M_F)
            (blockDiagMatrix (CStarAlgebra.cutDown ε_left a'_pos) c_F)) =
          padToMatrix L₂
            (blockDiagMatrix (CStarAlgebra.cutDown ε_left a'_pos) c_F) :=
      padToMatrix_padToMatrix h1M_le _
    have hstep_bd := padToMatrix_cuntzSubequiv (by omega : M_F + M_F ≤ L₂) hbd_eq
    change CStarAlgebra.CuntzSubequiv
        (padToMatrix L₂
          (blockDiagMatrix (padToMatrix M_F (CStarAlgebra.cutDown ε_left a'_pos)) c_F))
        (padToMatrix L₂ (padToMatrix (M_F + M_F)
          (blockDiagMatrix (CStarAlgebra.cutDown ε_left a'_pos) c_F))) at hstep_bd
    rw [hpad_l] at hstep_bd
    have hkm_pad := padToMatrix_cuntzSubequiv (Nat.le_add_right (M₂_l * n) M_F) hleft_km_A
    rw [padToMatrix_padToMatrix h1MF_le,
      padToMatrix_padToMatrix (show rkm * (N_left * n) ≤ M₂_l * n by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right n (le_max_right (1 + N_c) (rkm * N_left)))] at hkm_pad
    exact hstep_bd.trans hkm_pad
  have hrkm_l_le : rkm * (N_left * n) ≤ L₂ := by
    have h : rkm * (N_left * n) ≤ M₂_l * n := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right n (le_max_right (1 + N_c) (rkm * N_left))
    exact h.trans (Nat.le_add_right _ _)
  have hrkm_r_le : rkm * (b_right_size * M_F) ≤ M₂_r * M_F := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right M_F (le_max_right 1 (rkm * b_right_size))
  have hbd_rkm := (padToMatrix_blockDiagMatrix_cuntzEquiv
    hrkm_l_le hrkm_r_le
    (repeatBlockMatrix_nonneg rkm hb_left_A_nn)
    (repeatBlockMatrix_nonneg rkm hb_right_A_nn)).2
  have hrkm_le_S₂' : rkm * (N_left * n + b_right_size * M_F) ≤ S₂' := by
    calc rkm * (N_left * n + b_right_size * M_F)
        = rkm * (N_left * n) + rkm * (b_right_size * M_F) := Nat.mul_add _ _ _
      _ ≤ L₂ + M₂_r * M_F := Nat.add_le_add hrkm_l_le hrkm_r_le
  have hrkm_sum_le : rkm * (N_left * n) + rkm * (b_right_size * M_F) ≤ S₂' := by
    exact Nat.add_le_add hrkm_l_le hrkm_r_le
  have hreidx_rkm := (padToMatrix_reindexMatrix_cuntzEquiv hrkm_le_S₂' hrkm_sum_le
    (finCongr (Nat.mul_add rkm (N_left * n) (b_right_size * M_F)))
    (blockDiagMatrix_nonneg (repeatBlockMatrix_nonneg rkm hb_left_A_nn)
      (repeatBlockMatrix_nonneg rkm hb_right_A_nn))).2
  have hperm_rkm := padToMatrix_cuntzSubequiv hrkm_le_S₂'
    (repeatBlockMatrix_blockDiagMatrix_cuntzEquiv rkm (N_left * n) (b_right_size * M_F)
      hb_left_A_nn hb_right_A_nn).2
  have hstep2 :
      CStarAlgebra.CuntzSubequiv
        (padToMatrix S₂' (CStarAlgebra.cutDown ε a₀))
        (padToMatrix S₂' (repeatBlockMatrix rkm (blockDiagMatrix b_left_A b_right_A))) :=
    hp1.trans (hp2.trans ((blockDiagMatrix_cuntzSubequiv hleft_tot hright_km_A).trans
      (hbd_rkm.trans (hreidx_rkm.trans hperm_rkm))))
  have hn_le_S₂' : n ≤ S₂' := by
    calc n ≤ n + M_F := Nat.le_add_right _ _
      _ ≤ M₂_l * n := h1MF_le
      _ ≤ L₂ := Nat.le_add_right _ _
      _ ≤ S₂' := Nat.le_add_right _ _
  exact stabCuntzSubequiv_change_pad hn_le_S₂' hrkm_le_S₂' (le_max_left _ _) (le_max_right _ _)
    hstep2

/-- Unified two-stage $\mathrm{gTA}\Omega$ splitting combiner for Theorem 3.4: given a first-stage
decomposition $a_0 \approx a'_+ + a''$ ($a'' \approx q^2$), left witness $b_{\mathrm{left}}$
with $(a' - \varepsilon_{\mathrm{left}})_+ \oplus c_F \precsim (k+1)(m+1)\langle b_{\mathrm{left}}
\rangle$, and nonzero obstruction $c_F \in \mathrm{M}_{N_c n}(A)_+$, produces a second-stage
decomposition $a'' \approx a'''_+ + r_F$ in $D \in \Omega$, applies $m$-almost divisibility in
$D$ to $(a'''_+ - 3\varepsilon_0)_+$, and combines $b_{\mathrm{left}} \oplus b_{\mathrm{right}}$
to obtain both weak $(2, m)$-almost divisibility inequalities. -/
lemma combineWeakDivisibilitySplit {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (Ω : NonUnitalCStarClass.{u}) {m : ℕ}
    (hΩ_ad : ∀ (B : Type u) [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      Ω B → IsAlmostDivisible B m)
    (hMn_gta : ∀ (n : ℕ), 1 ≤ n → InGTA Ω (CStarMatrix (Fin n) (Fin n) A))
    {a : StabilizedPos A} {k : ℕ} {ε ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (h20ε₀ : 20 * ε₀ = ε)
    {a'_pos a'' q : CStarMatrix (Fin a.size) (Fin a.size) A}
    (ha'_pos_nn : 0 ≤ a'_pos) (ha''_nn : 0 ≤ a'')
    (hq_sa : IsSelfAdjoint q) (ha₀_split : ‖a.mat - (a'_pos + a'')‖ < ε₀)
    (ha''_qq : ‖a'' - q * q‖ < ε₀ / 3)
    {N_left N_c : ℕ} (hN_left : 1 ≤ N_left) (hN_c : 1 ≤ N_c)
    (b_left_A : CStarMatrix (Fin (N_left * a.size)) (Fin (N_left * a.size)) A)
    (hb_left_A_nn : 0 ≤ b_left_A)
    (c_F : CStarMatrix (Fin (N_c * a.size)) (Fin (N_c * a.size)) A)
    (hc_F_nn : 0 ≤ c_F) (hc_F_ne : c_F ≠ 0)
    {ε_left : ℝ} (hε_left : 0 < ε_left) (hε_sum : ε_left + 8 * ε₀ < 20 * ε₀)
    (hleft_k_A : CStarAlgebra.CuntzSubequiv
      (padToMatrix (max (k * N_left) 1 * a.size) (repeatBlockMatrix k b_left_A))
      (padToMatrix (max (k * N_left) 1 * a.size) a.mat))
    (hleft_km_A : CStarAlgebra.CuntzSubequiv
      (padToMatrix (max (1 + N_c) ((k + 1) * (m + 1) * N_left) * a.size)
        (blockDiagMatrix (CStarAlgebra.cutDown ε_left a'_pos) c_F))
      (padToMatrix (max (1 + N_c) ((k + 1) * (m + 1) * N_left) * a.size)
        (repeatBlockMatrix ((k + 1) * (m + 1)) b_left_A))) :
    ∃ (b : StabilizedPos A),
      let N₁ := max (k * b.size) (2 * a.size)
      let N₂ := max a.size ((k + 1) * (m + 1) * b.size)
      CStarAlgebra.CuntzSubequiv (padToMatrix N₁ (repeatBlockMatrix k b.mat))
        (padToMatrix N₁ (repeatBlockMatrix 2 a.mat)) ∧
      CStarAlgebra.CuntzSubequiv (padToMatrix N₂ (CStarAlgebra.cutDown ε a.mat))
        (padToMatrix N₂ (repeatBlockMatrix ((k + 1) * (m + 1)) b.mat)) := by
  let n := a.size
  have hn : 1 ≤ n := a.size_pos
  let a₀ := a.mat
  have ha₀_nn : 0 ≤ a₀ := a.nonneg
  let M_F := N_c * n
  have hM_F_le : n ≤ M_F := Nat.le_mul_of_pos_left n hN_c
  obtain ⟨D, hD_closed, a'''_pos, r_F, hD_Ω, ha'''_mem, ha'''_nn, hr_F_nn,
    ha₀_tot, ha'''_sub, hr_sub⟩ :=
    exists_gta_second_split Ω (hMn_gta M_F (Nat.mul_pos hN_c hn))
      ha₀_nn ha'_pos_nn ha''_nn hq_sa hε₀ ha₀_split ha''_qq hc_F_nn hc_F_ne
  obtain ⟨b_right_size, hb_right_pos, b_right_A, hb_right_A_nn, hright_cut3, hright_km_A⟩ :=
    @second_split_right_ad A _ _ _ Ω m k M_F hΩ_ad D hD_closed hD_Ω a'''_pos ha'''_mem ε₀ hε₀
  let b : StabilizedPos A :=
    { size := N_left * n + b_right_size * M_F
      size_pos := Nat.le_add_right_of_le (Nat.mul_pos hN_left hn)
      mat := blockDiagMatrix b_left_A b_right_A
      nonneg := blockDiagMatrix_nonneg hb_left_A_nn hb_right_A_nn }
  let M₁_r := max (k * b_right_size) 1
  refine ⟨b, ?_, ?_⟩
  · have hM₁r_MF : M_F ≤ M₁_r * M_F := by
      simpa using Nat.mul_le_mul_right M_F (le_max_right (k * b_right_size) 1)
    have hright_a :
        CStarAlgebra.CuntzSubequiv
          (padToMatrix (M₁_r * M_F) (repeatBlockMatrix k b_right_A))
          (padToMatrix (M₁_r * M_F) a₀) := by
      have hpad := padToMatrix_cuntzSubequiv hM₁r_MF ha'''_sub
      rw [padToMatrix_padToMatrix hM_F_le a₀] at hpad
      exact hright_cut3.trans hpad
    exact combine_first_ineq_step hn hN_c hb_left_A_nn hb_right_A_nn ha₀_nn hleft_k_A hright_a
  · exact combine_second_ineq_step hε₀ h20ε₀ hε_left hε_sum hN_c ha₀_nn ha'_pos_nn ha'''_nn
      hr_F_nn hc_F_nn hb_left_A_nn hb_right_A_nn ha₀_tot hr_sub hleft_km_A hright_km_A

end SecondSplitAndCombine

end Papers.arxiv_2310_12548
