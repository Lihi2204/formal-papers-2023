module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayad Al-Saidi, Alexey Kuznetsov, Mikhail
   Nediak, "On ordered beta distribution and the generalized incomplete beta function",
   arXiv:2305.00846 (v1), https://arxiv.org/abs/2305.00846. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00846.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Functional Identities for the Generalized Incomplete Beta Function

This module formalizes the reflection symmetry and Proposition 1
items (i)–(iv) of Al-Saidi, Kuznetsov, and Nediak (`arXiv:2305.00846v1`),
together with the boundary-isolated decomposition:

* Parameter slicing `prefixParams` and `revSuffixParams`.
* Reflection integral identity `integral_reflect_orderedSimplex`
  (`1_minus_z_symmetry`) and parameter reversal symmetry `genBeta_symm` (`B_symmetry`).
* Prefix and reversed-suffix sum identities `genIncompleteBeta_sum_symm` (`B_sum_identity`) and
  `genBeta_eq_sum_genIncompleteBeta` (`B_sum_identity_new`).
* Alternating simplex indicator identity `alternating_simplex_indicator_sum` (`indicator_identity`)
  and alternating incomplete beta sum `genIncompleteBeta_sum_symm2` (`B_sum_identity2`).
* Recursive integral identity `genIncompleteBeta_succ_eq_integral` (`B_integral_identity`).
-/

public section

namespace Papers.arxiv_2305_00846

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

/-! ### Prefix and Reversed-Suffix Parameter Slices -/

/-- Prefix sub-tuple $(a_1, \dots, a_k)$ of $a : \mathrm{Fin}\,n \to \mathbb{R}$ for $k \le n$. -/
@[expose] def prefixParams {n : ℕ} (a : Fin n → ℝ) (k : ℕ) (hk : k ≤ n := by omega) : Fin k → ℝ :=
  fun i ↦ a ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩

/-- Reversed suffix sub-tuple $(a_n, a_{n-1}, \dots, a_{k+1})$ of $a : \mathrm{Fin}\,n \to
\mathbb{R}$ for $k \le n$. -/
@[expose] def revSuffixParams {n : ℕ} (a : Fin n → ℝ) (k : ℕ) (hk : k ≤ n := by omega) :
    Fin (n - k) → ℝ :=
  fun i ↦ a ⟨n - 1 - i.1, by omega⟩

@[simp]
theorem prefixParams_apply {n : ℕ} (a : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) (i : Fin k) :
    prefixParams a k hk i = a ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ :=
  rfl

@[simp]
theorem revSuffixParams_apply {n : ℕ} (a : Fin n → ℝ) (k : ℕ) (hk : k ≤ n) (i : Fin (n - k)) :
    revSuffixParams a k hk i = a ⟨n - 1 - i.1, by omega⟩ :=
  rfl

@[simp]
theorem prefixParams_self {n : ℕ} (a : Fin n → ℝ) (hk : n ≤ n := le_rfl) :
    prefixParams a n hk = a := by
  ext i; rfl

@[simp]
theorem revSuffixParams_zero {n : ℕ} (a : Fin n → ℝ) (hk : 0 ≤ n := Nat.zero_le n) :
    revSuffixParams a 0 hk = fun i ↦ a (Fin.rev i) := by
  ext i
  simp only [revSuffixParams_apply]
  congr 1
  apply Fin.ext
  have := i.isLt
  rw [Fin.val_rev]
  dsimp only
  omega

theorem orderedSimplex_eq_orderedSimplexUpTo (n : ℕ) :
    orderedSimplex n = orderedSimplexUpTo n 1 := by
  ext x; exact mem_orderedSimplex_iff

/-! ### Reflection Involution and Kernel Symmetry -/

/-- The reflection involution $x \mapsto (1 - x_n, \dots, 1 - x_1)$ on $\mathbb{R}^n$. -/
@[expose] def reflectSimplexEquiv (n : ℕ) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun x i := 1 - x (Fin.rev i)
  invFun x i := 1 - x (Fin.rev i)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  measurable_toFun :=
    Measurable.of_eval fun i ↦ measurable_const.sub (measurable_pi_apply (Fin.rev i))
  measurable_invFun :=
    Measurable.of_eval fun i ↦ measurable_const.sub (measurable_pi_apply (Fin.rev i))

private lemma volume_preserving_subLeft_one :
    MeasurePreserving (MeasurableEquiv.subLeft (1 : ℝ)) volume volume where
  measurable := (MeasurableEquiv.subLeft (1 : ℝ)).measurable
  map_eq := by
    have hcomp : (⇑(MeasurableEquiv.subLeft (1 : ℝ)) : ℝ → ℝ) =
        (fun x : ℝ ↦ 1 + x) ∘ Neg.neg := by
      ext x; change 1 - x = 1 + -x; ring
    rw [hcomp, ← Measure.map_map (measurable_const_add 1) measurable_neg,
      Measure.map_neg_eq_self, (measurePreserving_add_left volume (1 : ℝ)).map_eq]

theorem volume_preserving_reflectSimplexEquiv (n : ℕ) :
    MeasurePreserving (reflectSimplexEquiv n) volume volume := by
  have h := volume_preserving_arrowCongr' (α₁ := Fin n) (α₂ := Fin n)
    Fin.revPerm (MeasurableEquiv.subLeft (1 : ℝ)) volume_preserving_subLeft_one
  have heq : (⇑(MeasurableEquiv.arrowCongr' (α₁ := Fin n) (α₂ := Fin n)
      Fin.revPerm (MeasurableEquiv.subLeft (1 : ℝ))) :
      (Fin n → ℝ) → (Fin n → ℝ)) = reflectSimplexEquiv n := by
    ext x i; rfl
  rwa [heq] at h

theorem reflectSimplexEquiv_preimage_orderedSimplexUpTo (n : ℕ) (z : ℝ) :
    (reflectSimplexEquiv n) ⁻¹' orderedSimplexUpTo n (1 - z) =
      {x : Fin n → ℝ | (∀ i, z ≤ x i) ∧ Monotone x ∧ (∀ i, x i ≤ 1)} := by
  ext x
  simp only [mem_preimage, reflectSimplexEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    mem_orderedSimplexUpTo_iff, mem_ofPred_eq]
  refine ⟨fun ⟨h0, hmono, h1⟩ ↦ ⟨fun j ↦ ?_, fun i j hij ↦ ?_, fun j ↦ ?_⟩,
    fun ⟨hz, hmono, h1⟩ ↦ ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩⟩
  · have := h1 (Fin.rev j); simp only [Fin.rev_rev] at this; linarith
  · have := hmono (Fin.rev_le_rev.mpr hij); simp only [Fin.rev_rev] at this; linarith
  · have := h0 (Fin.rev j); simp only [Fin.rev_rev] at this; linarith
  · linarith [h1 (Fin.rev i)]
  · linarith [hmono (Fin.rev_le_rev.mpr hij)]
  · linarith [hz (Fin.rev i)]

theorem genBetaIntegrand_reflectSimplexEquiv {n : ℕ} (a b : Fin n → ℝ) (x : Fin n → ℝ) :
    genBetaIntegrand (fun i ↦ b (Fin.rev i)) (fun i ↦ a (Fin.rev i))
      (reflectSimplexEquiv n x) = genBetaIntegrand a b x := by
  simp only [genBetaIntegrand_def, reflectSimplexEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
    sub_sub_cancel]
  rw [← Equiv.prod_comp Fin.revPerm (fun j : Fin n ↦ x j ^ (a j - 1) * (1 - x j) ^ (b j - 1))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Fin.revPerm_apply]
  ring

/-- Reflection integral identity (Equation `1_minus_z_symmetry`): integrating the kernel of
`genBetaIntegrand a b` over $\{z \le x_1 \le \dots \le x_n \le 1\}$ equals
$B(b_n, \dots, b_1; a_n, \dots, a_1 \mid 1 - z)$. -/
theorem integral_reflect_orderedSimplex {n : ℕ} (a b : Fin n → ℝ) (z : ℝ) :
    ∫ x in {x : Fin n → ℝ | (∀ i, z ≤ x i) ∧ Monotone x ∧ (∀ i, x i ≤ 1)},
      genBetaIntegrand a b x =
      genIncompleteBeta (fun i ↦ b (Fin.rev i)) (fun i ↦ a (Fin.rev i)) (1 - z) := by
  have hm : MeasurableSet {x : Fin n → ℝ | (∀ i, z ≤ x i) ∧ Monotone x ∧ (∀ i, x i ≤ 1)} := by
    rw [← reflectSimplexEquiv_preimage_orderedSimplexUpTo]
    exact (reflectSimplexEquiv n).measurable (measurableSet_orderedSimplexUpTo n (1 - z))
  rw [genIncompleteBeta_def,
    ← (volume_preserving_reflectSimplexEquiv n).setIntegral_preimage_emb
      (reflectSimplexEquiv n).measurableEmbedding _ (orderedSimplexUpTo n (1 - z)),
    reflectSimplexEquiv_preimage_orderedSimplexUpTo]
  exact setIntegral_congr_fun hm fun x _ ↦
    (genBetaIntegrand_reflectSimplexEquiv a b x).symm

/-- Parameter reversal symmetry $B(a_1, \dots, a_n; b_1, \dots, b_n) =
B(b_n, \dots, b_1; a_n, \dots, a_1)$ (Proposition `Proposition1`(i), Equation `B_symmetry`). -/
theorem genBeta_symm {n : ℕ} (a b : Fin n → ℝ) :
    genBeta a b = genBeta (fun i ↦ b (Fin.rev i)) (fun i ↦ a (Fin.rev i)) := by
  have h := integral_reflect_orderedSimplex a b 0
  have hset : {x : Fin n → ℝ | (∀ i, (0 : ℝ) ≤ x i) ∧ Monotone x ∧ (∀ i, x i ≤ 1)} =
      orderedSimplexUpTo n 1 := by
    ext x; simp [mem_orderedSimplexUpTo_iff]
  rw [hset] at h
  simpa [genBeta_def, genIncompleteBeta_def] using h

/-! ### Coordinate Splitting and Partition of the Ordered Simplex -/

/-- Splitting $\mathbb{R}^n$ into the first $m$ coordinates and last $n - m$ coordinates. -/
def splitCoordEquiv (n m : ℕ) (hm : m ≤ n) :
    (Fin n → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin (n - m) → ℝ) where
  toFun x := (fun i ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩, fun j ↦ x ⟨m + j.1, by omega⟩)
  invFun p idx := if h : idx.1 < m then p.1 ⟨idx.1, h⟩ else p.2 ⟨idx.1 - m, by omega⟩
  left_inv x := by
    ext idx
    by_cases h : idx.1 < m
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp only; omega))
  right_inv p := by
    ext i
    · simp [i.2]
    · have h : ¬ m + i.1 < m := by omega
      simp only [h, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))
  measurable_toFun := Measurable.prodMk
    (Measurable.of_eval fun i ↦ measurable_pi_apply _)
    (Measurable.of_eval fun j ↦ measurable_pi_apply _)
  measurable_invFun := by
    refine Measurable.of_eval fun idx ↦ ?_
    change Measurable fun p : (Fin m → ℝ) × (Fin (n - m) → ℝ) ↦
      if h' : idx.1 < m then p.1 ⟨idx.1, h'⟩ else p.2 ⟨idx.1 - m, by omega⟩
    by_cases h : idx.1 < m
    · have hfn : (fun p : (Fin m → ℝ) × (Fin (n - m) → ℝ) ↦
          if h' : idx.1 < m then p.1 ⟨idx.1, h'⟩ else p.2 ⟨idx.1 - m, by omega⟩) =
          fun p ↦ p.1 ⟨idx.1, h⟩ := by
        ext p; simp [h]
      rw [hfn]
      exact (measurable_pi_apply _).comp measurable_fst
    · have hfn : (fun p : (Fin m → ℝ) × (Fin (n - m) → ℝ) ↦
          if h' : idx.1 < m then p.1 ⟨idx.1, h'⟩ else p.2 ⟨idx.1 - m, by omega⟩) =
          fun p ↦ p.2 ⟨idx.1 - m, by omega⟩ := by
        ext p; simp [h]
      rw [hfn]
      exact (measurable_pi_apply _).comp measurable_snd

@[simp]
theorem splitCoordEquiv_apply_fst {n m : ℕ} (hm : m ≤ n) (x : Fin n → ℝ) (i : Fin m) :
    (splitCoordEquiv n m hm x).1 i = x ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ := by
  unfold splitCoordEquiv
  rfl

@[simp]
theorem splitCoordEquiv_apply_snd {n m : ℕ} (hm : m ≤ n) (x : Fin n → ℝ) (j : Fin (n - m)) :
    (splitCoordEquiv n m hm x).2 j = x ⟨m + j.1, by omega⟩ := by
  unfold splitCoordEquiv
  rfl

theorem splitCoordEquiv_symm_apply {n m : ℕ} (hm : m ≤ n)
    (p : (Fin m → ℝ) × (Fin (n - m) → ℝ)) (idx : Fin n) :
    (splitCoordEquiv n m hm).symm p idx =
      if h : idx.1 < m then p.1 ⟨idx.1, h⟩ else p.2 ⟨idx.1 - m, by omega⟩ := by
  unfold splitCoordEquiv
  rfl

theorem volume_preserving_splitCoordEquiv (n m : ℕ) (hm : m ≤ n) :
    MeasurePreserving (splitCoordEquiv n m hm) volume volume := by
  let p : Fin n → Prop := fun i ↦ i.1 < m
  let e₁ : {i : Fin n // p i} ≃ Fin m :=
    { toFun := fun i ↦ ⟨i.1.1, i.2⟩
      invFun := fun i ↦ ⟨⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩, i.2⟩
      left_inv := fun i ↦ by ext; rfl
      right_inv := fun i ↦ by ext; rfl }
  let e₂ : {i : Fin n // ¬ p i} ≃ Fin (n - m) :=
    { toFun := fun i ↦ ⟨i.1.1 - m, by have := i.2; simp only [p, not_lt] at this; omega⟩
      invFun := fun j ↦ ⟨⟨m + j.1, by omega⟩, by simp [p]⟩
      left_inv := fun i ↦ by
        have := i.2; simp only [p, not_lt] at this
        ext; simp; omega
      right_inv := fun j ↦ by ext; simp }
  let f₁ := MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ ℝ) e₁
  let f₂ := MeasurableEquiv.piCongrLeft (fun _ : Fin (n - m) ↦ ℝ) e₂
  let g := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) p
  have hg : MeasurePreserving g volume volume :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) p
  have hf₁ : MeasurePreserving f₁ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin m ↦ ℝ) e₁
  have hf₂ : MeasurePreserving f₂ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (n - m) ↦ ℝ) e₂
  have hprod : MeasurePreserving (f₁.prodCongr f₂) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact hf₁.prod hf₂
  have hcomp : (⇑(f₁.prodCongr f₂) ∘ ⇑g : (Fin n → ℝ) → (Fin m → ℝ) × (Fin (n - m) → ℝ)) =
      splitCoordEquiv n m hm := by
    ext x i
    · simp [f₁, f₂, g, e₁, splitCoordEquiv_apply_fst, MeasurableEquiv.prodCongr,
        MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']
    · simp only [Function.comp_apply, MeasurableEquiv.prodCongr,
        MeasurableEquiv.piEquivPiSubtypeProd_apply, f₂, g, e₂, splitCoordEquiv_apply_snd,
        MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, Prod.map_apply,
        MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft',
        Equiv.coe_fn_symm_mk]
      simp
  rw [← hcomp]
  exact hprod.comp hg

theorem genBetaIntegrand_splitCoordEquiv_symm {n m : ℕ} (hm : m ≤ n) (a b : Fin n → ℝ)
    (y : Fin m → ℝ) (w : Fin (n - m) → ℝ) :
    genBetaIntegrand a b ((splitCoordEquiv n m hm).symm (y, w)) =
      genBetaIntegrand (prefixParams a m hm) (prefixParams b m hm) y *
        genBetaIntegrand (fun j : Fin (n - m) ↦ a ⟨m + j.1, by omega⟩)
          (fun j : Fin (n - m) ↦ b ⟨m + j.1, by omega⟩) w := by
  simp only [genBetaIntegrand_def, prefixParams_apply]
  have hpart : ∀ idx ∈ (Finset.univ : Finset (Fin n)),
      ((splitCoordEquiv n m hm).symm (y, w) idx) ^ (a idx - 1) *
        (1 - (splitCoordEquiv n m hm).symm (y, w) idx) ^ (b idx - 1) =
      if h : idx.1 < m then
        y ⟨idx.1, h⟩ ^ (a idx - 1) * (1 - y ⟨idx.1, h⟩) ^ (b idx - 1)
      else
        w ⟨idx.1 - m, by omega⟩ ^ (a idx - 1) * (1 - w ⟨idx.1 - m, by omega⟩) ^ (b idx - 1) := by
    intro idx _
    by_cases h : idx.1 < m <;> simp [splitCoordEquiv_symm_apply, h]
  rw [Finset.prod_congr rfl hpart, Finset.prod_dite]
  congr 1
  · refine Finset.prod_bij (fun (i : {idx : Fin n // idx ∈ Finset.univ.filter (fun idx : Fin n ↦
        idx.1 < m)}) _ ↦ (⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h; ext; exact Fin.mk.inj h
    · intro j _
      refine ⟨⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩, Finset.mem_univ _, ?_⟩
      ext; rfl
    · intro i _; rfl
  · refine Finset.prod_bij (fun (i : {idx : Fin n // idx ∈ Finset.univ.filter (fun idx : Fin n ↦
        ¬ idx.1 < m)}) _ ↦ (⟨i.1.1 - m, by have := (Finset.mem_filter.mp i.2).2; omega⟩ :
          Fin (n - m))) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ _ i₂ _ h
      have h1 := (Finset.mem_filter.mp i₁.2).2
      have h2 := (Finset.mem_filter.mp i₂.2).2
      have hinj := Fin.mk.inj h
      ext; omega
    · intro j _
      have hj := j.isLt
      refine ⟨⟨⟨m + j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩, Finset.mem_univ _, ?_⟩
      apply Fin.ext; dsimp only; omega
    · intro i _
      have h1 := (Finset.mem_filter.mp i.2).2
      have hidx : (⟨m + (i.1.1 - m), by omega⟩ : Fin n) = i.1 := by
        apply Fin.ext; dsimp only; omega
      dsimp only
      rw [hidx]

/-- The slice of $\mathbb{R}^n$ where the first $m$ coordinates are $\le z$ and the remaining
$n - m$ coordinates are $> z$. -/
@[expose] def simplexSplitSet (n m : ℕ) (hm : m ≤ n) (z : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin m, x ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ ≤ z) ∧
       (∀ j : Fin (n - m), z < x ⟨m + j.1, by omega⟩)}

theorem mem_simplexSplitSet_iff {n m : ℕ} (hm : m ≤ n) (z : ℝ) (x : Fin n → ℝ) :
    x ∈ simplexSplitSet n m hm z ↔
      (∀ i : Fin m, x ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ ≤ z) ∧
        (∀ j : Fin (n - m), z < x ⟨m + j.1, by omega⟩) :=
  Iff.rfl

theorem measurableSet_simplexSplitSet (n m : ℕ) (hm : m ≤ n) (z : ℝ) :
    MeasurableSet (simplexSplitSet n m hm z) := by
  have heq : simplexSplitSet n m hm z =
      (⋂ i : Fin m, {x : Fin n → ℝ | x ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ ≤ z}) ∩
      (⋂ j : Fin (n - m), {x : Fin n → ℝ | z < x ⟨m + j.1, by omega⟩}) := by
    ext x; simp [simplexSplitSet]
  rw [heq]
  exact (MeasurableSet.iInter fun i ↦
    measurableSet_le (measurable_pi_apply _) measurable_const).inter
    (MeasurableSet.iInter fun j ↦
      measurableSet_lt measurable_const (measurable_pi_apply _))

private lemma splitCoordEquiv_preimage_prod_simplex (n m : ℕ) (hm : m ≤ n) {z : ℝ}
    (hz : z ∈ Set.Icc 0 1) :
    (splitCoordEquiv n m hm) ⁻¹'
      (orderedSimplexUpTo m z ×ˢ
        {w : Fin (n - m) → ℝ | (∀ j, z < w j) ∧ Monotone w ∧ (∀ j, w j ≤ 1)}) =
      simplexSplitSet n m hm z ∩ orderedSimplex n := by
  ext x
  simp only [mem_preimage, mem_prod, mem_orderedSimplexUpTo_iff, mem_ofPred_eq,
    mem_inter_iff, simplexSplitSet, mem_orderedSimplex_iff, splitCoordEquiv_apply_fst,
    splitCoordEquiv_apply_snd]
  constructor
  · rintro ⟨⟨hy0, hymono, hyz⟩, ⟨hwz, hwmono, hw1⟩⟩
    refine ⟨⟨hyz, hwz⟩, ⟨fun idx ↦ ?_, fun i j hij ↦ ?_, fun idx ↦ ?_⟩⟩
    · by_cases h : idx.1 < m
      · exact hy0 ⟨idx.1, h⟩
      · have hwj := hwz ⟨idx.1 - m, by omega⟩
        have hidx : (⟨m + (idx.1 - m), by omega⟩ : Fin n) = idx := by ext; dsimp only; omega
        rw [hidx] at hwj
        exact hz.1.trans hwj.le
    · by_cases hi : i.1 < m
      · by_cases hj : j.1 < m
        · exact hymono (show (⟨i.1, hi⟩ : Fin m) ≤ ⟨j.1, hj⟩ from Fin.mk_le_mk.mpr hij)
        · have hwj := hwz ⟨j.1 - m, by omega⟩
          have hjx : (⟨m + (j.1 - m), by omega⟩ : Fin n) = j := by ext; dsimp only; omega
          rw [hjx] at hwj
          exact (hyz ⟨i.1, hi⟩).trans hwj.le
      · have hj : ¬ j.1 < m := by omega
        have hmon := hwmono (show (⟨i.1 - m, by omega⟩ : Fin (n - m)) ≤ ⟨j.1 - m, by omega⟩ from
          Fin.mk_le_mk.mpr (by omega))
        have hix : (⟨m + (i.1 - m), by omega⟩ : Fin n) = i := by ext; dsimp only; omega
        have hjx : (⟨m + (j.1 - m), by omega⟩ : Fin n) = j := by ext; dsimp only; omega
        simp only [splitCoordEquiv_apply_snd] at hmon
        rw [hix, hjx] at hmon
        exact hmon
    · by_cases h : idx.1 < m
      · exact (hyz ⟨idx.1, h⟩).trans hz.2
      · have hwj := hw1 ⟨idx.1 - m, by omega⟩
        have hidx : (⟨m + (idx.1 - m), by omega⟩ : Fin n) = idx := by ext; dsimp only; omega
        rwa [hidx] at hwj
  · rintro ⟨⟨hxz, hxgt⟩, ⟨hx0, hxmono, hx1⟩⟩
    refine ⟨⟨fun i ↦ hx0 _, fun i j hij ↦ hxmono (Fin.mk_le_mk.mpr hij), hxz⟩,
      ⟨hxgt, fun i j hij ↦ hxmono (Fin.mk_le_mk.mpr (by omega)), fun j ↦ hx1 _⟩⟩

private lemma measurableSet_imp_le {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (p : Prop) :
    MeasurableSet {x : α | p → f x ≤ g x} := by
  by_cases hp : p <;> simp [hp, measurableSet_le hf hg]

private lemma measurableSet_imp_lt {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (p : Prop) :
    MeasurableSet {x : α | p → f x < g x} := by
  by_cases hp : p <;> simp [hp, measurableSet_lt hf hg]

private lemma volume_coord_eq_zero (k : ℕ) (j : Fin k) (z : ℝ) :
    volume {w : Fin k → ℝ | w j = z} = 0 := by
  rcases k with _ | k'
  · exact Fin.elim0 j
  · let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) ↦ ℝ) j
    have he := volume_preserving_piFinSuccAbove (fun _ : Fin (k' + 1) ↦ ℝ) j
    have hm : MeasurableSet ({z} ×ˢ (Set.univ : Set (Fin k' → ℝ))) :=
      (measurableSet_singleton z).prod MeasurableSet.univ
    have hpre : e ⁻¹' ({z} ×ˢ (Set.univ : Set (Fin k' → ℝ))) =
        {w : Fin (k' + 1) → ℝ | w j = z} := by
      ext w
      simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
    rw [← hpre, he.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod,
      Measure.prod_prod]
    simp

private lemma upperSimplex_strict_ae_eq (k : ℕ) (z : ℝ) :
    {w : Fin k → ℝ | (∀ j, z < w j) ∧ Monotone w ∧ (∀ j, w j ≤ 1)} =ᵐ[volume]
      {w : Fin k → ℝ | (∀ j, z ≤ w j) ∧ Monotone w ∧ (∀ j, w j ≤ 1)} := by
  have hdiff : {w : Fin k → ℝ | (∀ j, z ≤ w j) ∧ Monotone w ∧ (∀ j, w j ≤ 1)} \
      {w : Fin k → ℝ | (∀ j, z < w j) ∧ Monotone w ∧ (∀ j, w j ≤ 1)} ⊆
      ⋃ j : Fin k, {w : Fin k → ℝ | w j = z} := by
    intro w ⟨⟨hz, hmono, h1⟩, hnot⟩
    simp only [mem_ofPred_eq, not_and_or, not_forall, not_lt] at hnot
    rcases hnot with ⟨j, hj⟩ | h | ⟨j, hj⟩
    · exact mem_iUnion.mpr ⟨j, le_antisymm hj (hz j)⟩
    · exact absurd hmono h
    · exact absurd (h1 j) hj
  have hnull : volume (⋃ j : Fin k, {w : Fin k → ℝ | w j = z}) = 0 :=
    measure_iUnion_null fun j ↦ volume_coord_eq_zero k j z
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with w hw
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun j ↦ (h1 j).le, h2, h3⟩, fun h ↦ ?_⟩
  by_contra hnot
  exact hw (hdiff ⟨h, hnot⟩)

theorem setIntegral_simplexSplitSet {n m : ℕ} (hm : m ≤ n) (a b : Fin n → ℝ)
    {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    ∫ x in simplexSplitSet n m hm z ∩ orderedSimplex n, genBetaIntegrand a b x =
      genIncompleteBeta (prefixParams a m hm) (prefixParams b m hm) z *
        genIncompleteBeta (revSuffixParams b m hm) (revSuffixParams a m hm) (1 - z) := by
  let S₁ := orderedSimplexUpTo m z
  let S₂ := {w : Fin (n - m) → ℝ | (∀ j, z < w j) ∧ Monotone w ∧ (∀ j, w j ≤ 1)}
  have he := volume_preserving_splitCoordEquiv n m hm
  have hS₂_meas : MeasurableSet S₂ := by
    have heq : S₂ =
        (⋂ j : Fin (n - m), {w : Fin (n - m) → ℝ | z < w j}) ∩
        ((⋂ i : Fin (n - m), ⋂ j : Fin (n - m),
          {w : Fin (n - m) → ℝ | i ≤ j → w i ≤ w j}) ∩
         (⋂ j : Fin (n - m), {w : Fin (n - m) → ℝ | w j ≤ 1})) := by
      ext w; simp only [S₂, mem_ofPred_eq, mem_inter_iff, mem_iInter]; tauto
    rw [heq]
    exact (MeasurableSet.iInter fun j ↦
        measurableSet_lt measurable_const (measurable_pi_apply j)).inter
      ((MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        measurableSet_imp_le (measurable_pi_apply i) (measurable_pi_apply j) (i ≤ j)).inter
      (MeasurableSet.iInter fun j ↦ measurableSet_le (measurable_pi_apply j) measurable_const))
  have hrew : ∫ x in (splitCoordEquiv n m hm) ⁻¹' (S₁ ×ˢ S₂), genBetaIntegrand a b x =
      ∫ x in (splitCoordEquiv n m hm) ⁻¹' (S₁ ×ˢ S₂),
        genBetaIntegrand a b ((splitCoordEquiv n m hm).symm (splitCoordEquiv n m hm x)) :=
    setIntegral_congr_fun ((splitCoordEquiv n m hm).measurable
      ((measurableSet_orderedSimplexUpTo m z).prod hS₂_meas)) (fun x _ ↦ by simp)
  rw [← splitCoordEquiv_preimage_prod_simplex n m hm hz, hrew,
    ← setIntegral_map_equiv (splitCoordEquiv n m hm)
      (fun p ↦ genBetaIntegrand a b ((splitCoordEquiv n m hm).symm p)) (S₁ ×ˢ S₂),
    he.map_eq, Measure.volume_eq_prod]
  have hcongr : ∀ p ∈ S₁ ×ˢ S₂,
      genBetaIntegrand a b ((splitCoordEquiv n m hm).symm p) =
        genBetaIntegrand (prefixParams a m hm) (prefixParams b m hm) p.1 *
          genBetaIntegrand (fun j : Fin (n - m) ↦ a ⟨m + j.1, by omega⟩)
            (fun j : Fin (n - m) ↦ b ⟨m + j.1, by omega⟩) p.2 := by
    rintro ⟨y, w⟩ _
    exact genBetaIntegrand_splitCoordEquiv_symm hm a b y w
  rw [setIntegral_congr_fun (μ := volume.prod volume)
      ((measurableSet_orderedSimplexUpTo m z).prod hS₂_meas) hcongr,
    setIntegral_prod_mul, ← genIncompleteBeta_def,
    setIntegral_congr_set (upperSimplex_strict_ae_eq (n - m) z),
    integral_reflect_orderedSimplex]
  congr 2 <;> (ext i; simp only [revSuffixParams_apply, Fin.val_rev]
               congr 1; apply Fin.ext; have := i.isLt; dsimp only; omega)

theorem pairwiseDisjoint_simplexSplitSet (n : ℕ) (z : ℝ) :
    (Set.univ : Set (Fin (n + 1))).PairwiseDisjoint
      (fun k : Fin (n + 1) ↦ simplexSplitSet n k.1 (Nat.le_of_lt_succ k.isLt) z) := by
  intro k₁ _ k₂ _ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
  · exact this (Set.mem_univ k₂) (Set.mem_univ k₁) hne.symm hx₂ hx₁
      (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm)
  have hk₁ := k₁.isLt
  have h1 : z < x ⟨k₁.1, by omega⟩ := by
    simpa using hx₁.2 ⟨0, by omega⟩
  have h2 : x ⟨k₁.1, by omega⟩ ≤ z :=
    hx₂.1 ⟨k₁.1, hlt⟩
  linarith

theorem orderedSimplex_eq_biUnion_simplexSplitSet (n : ℕ) (z : ℝ) :
    orderedSimplex n =
      ⋃ k ∈ (Finset.univ : Finset (Fin (n + 1))),
        (simplexSplitSet n k.1 (Nat.le_of_lt_succ k.isLt) z ∩ orderedSimplex n) := by
  ext x
  simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_inter_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx⟩ ↦ hx⟩
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i ≤ z
  refine ⟨⟨s.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s)⟩, ?_, hx⟩
  have hiff : ∀ i : Fin n, x i ≤ z ↔ i.1 < s.card := by
    intro i
    constructor
    · intro hxi
      have hsub : Finset.Iic i ⊆ s := by
        intro j hj
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ j, (hx.2.1 (Finset.mem_Iic.mp hj)).trans hxi⟩
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hcard
      omega
    · intro hilt
      by_contra hnot
      push Not at hnot
      have hsub : s ⊆ Finset.Iio i := by
        intro j hj
        rw [Finset.mem_Iio]
        by_contra hij
        push Not at hij
        have hle := (Finset.mem_filter.mp hj).2
        linarith [hx.2.1 hij]
      have hcard := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hcard
      omega
  refine ⟨fun i ↦ (hiff _).mpr i.2, fun j ↦ lt_of_not_ge fun hle ↦ ?_⟩
  have hj := j.isLt
  dsimp only at hj
  have hlt := (hiff ⟨s.card + j.1, by omega⟩).mp hle
  change s.card + j.1 < s.card at hlt
  omega

/-! ### Proposition 1: Identities for the Generalized Incomplete Beta Function -/

/-- Prefix/reversed-suffix sum identity (Proposition `Proposition1`(ii), Equation
`B_sum_identity`):
$\sum_{k=0}^n B(a_1, \dots, a_k; b_1, \dots, b_k \mid z) B(b_n, \dots, b_{k+1}; a_n, \dots, a_{k+1}
\mid 1 - z) = B(a_1, \dots, a_n; b_1, \dots, b_n)$. -/
theorem genIncompleteBeta_sum_symm {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    ∑ k : Fin (n + 1),
      genIncompleteBeta (prefixParams a k.1 (Nat.le_of_lt_succ k.isLt))
        (prefixParams b k.1 (Nat.le_of_lt_succ k.isLt)) z *
      genIncompleteBeta (revSuffixParams b k.1 (Nat.le_of_lt_succ k.isLt))
        (revSuffixParams a k.1 (Nat.le_of_lt_succ k.isLt)) (1 - z) =
      genBeta a b := by
  have hint := integrableOn_genBetaIntegrand_orderedSimplex ha hb
  have hdisj : (↑(Finset.univ : Finset (Fin (n + 1))) : Set (Fin (n + 1))).PairwiseDisjoint
      (fun k : Fin (n + 1) ↦
        simplexSplitSet n k.1 (Nat.le_of_lt_succ k.isLt) z ∩ orderedSimplex n) := by
    intro k₁ _ k₂ _ hne
    exact (pairwiseDisjoint_simplexSplitSet n z trivial trivial hne).mono
      inter_subset_left inter_subset_left
  calc
    ∑ k : Fin (n + 1),
        genIncompleteBeta (prefixParams a k.1 (Nat.le_of_lt_succ k.isLt))
          (prefixParams b k.1 (Nat.le_of_lt_succ k.isLt)) z *
        genIncompleteBeta (revSuffixParams b k.1 (Nat.le_of_lt_succ k.isLt))
          (revSuffixParams a k.1 (Nat.le_of_lt_succ k.isLt)) (1 - z)
      = ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))),
          ∫ x in simplexSplitSet n k.1 (Nat.le_of_lt_succ k.isLt) z ∩ orderedSimplex n,
            genBetaIntegrand a b x := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact (setIntegral_simplexSplitSet (Nat.le_of_lt_succ k.isLt) a b hz).symm
    _ = ∫ x in ⋃ k ∈ (Finset.univ : Finset (Fin (n + 1))),
          (simplexSplitSet n k.1 (Nat.le_of_lt_succ k.isLt) z ∩ orderedSimplex n),
          genBetaIntegrand a b x := by
        rw [← integral_biUnion_finset Finset.univ
          (fun k _ ↦ (measurableSet_simplexSplitSet n k.1 _ z).inter
            (measurableSet_orderedSimplex n))
          hdisj (fun k _ ↦ hint.mono_set inter_subset_right)]
    _ = genBeta a b := by
        rw [← orderedSimplex_eq_biUnion_simplexSplitSet n z,
          orderedSimplex_eq_orderedSimplexUpTo n, genBeta_def, genIncompleteBeta_def]

/-- Boundary-isolated decomposition of $B(a; b)$ (Equation `B_sum_identity_new`) for $n \ge 1$. -/
theorem genBeta_eq_sum_genIncompleteBeta {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    genBeta a b =
      genIncompleteBeta a b z +
      genIncompleteBeta (fun i ↦ b (Fin.rev i)) (fun i ↦ a (Fin.rev i)) (1 - z) +
      ∑ k : Fin (n - 1),
        genIncompleteBeta (prefixParams a (k.1 + 1)) (prefixParams b (k.1 + 1)) z *
        genIncompleteBeta (revSuffixParams b (k.1 + 1)) (revSuffixParams a (k.1 + 1)) (1 - z) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsum := (genIncompleteBeta_sum_symm ha hb hz).symm
  rw [Fin.sum_univ_succ] at hsum
  rw [Fin.sum_univ_castSucc] at hsum
  have h0 : genIncompleteBeta (prefixParams a (0 : Fin (m + 2)).1
      (Nat.le_of_lt_succ (0 : Fin (m + 2)).isLt))
      (prefixParams b (0 : Fin (m + 2)).1
      (Nat.le_of_lt_succ (0 : Fin (m + 2)).isLt)) z *
      genIncompleteBeta (revSuffixParams b (0 : Fin (m + 2)).1
      (Nat.le_of_lt_succ (0 : Fin (m + 2)).isLt))
      (revSuffixParams a (0 : Fin (m + 2)).1
      (Nat.le_of_lt_succ (0 : Fin (m + 2)).isLt)) (1 - z) =
      genIncompleteBeta (fun i ↦ b (Fin.rev i)) (fun i ↦ a (Fin.rev i)) (1 - z) := by
    simp only [Fin.val_zero]
    rw [genIncompleteBeta_zero, one_mul, revSuffixParams_zero, revSuffixParams_zero]
  have hlast : genIncompleteBeta (prefixParams a (Fin.last m).succ.1
      (Nat.le_of_lt_succ (Fin.last m).succ.isLt))
      (prefixParams b (Fin.last m).succ.1
      (Nat.le_of_lt_succ (Fin.last m).succ.isLt)) z *
      genIncompleteBeta (revSuffixParams b (Fin.last m).succ.1
      (Nat.le_of_lt_succ (Fin.last m).succ.isLt))
      (revSuffixParams a (Fin.last m).succ.1
      (Nat.le_of_lt_succ (Fin.last m).succ.isLt)) (1 - z) =
      genIncompleteBeta a b z := by
    have hemp : genIncompleteBeta
        (revSuffixParams b (Fin.last m).succ.1
          (Nat.le_of_lt_succ (Fin.last m).succ.isLt))
        (revSuffixParams a (Fin.last m).succ.1
          (Nat.le_of_lt_succ (Fin.last m).succ.isLt)) (1 - z) = 1 := by
      simp only [Fin.val_succ, Fin.val_last]
      have hzero : ∀ (d : ℕ) (hd : d = 0) (u v : Fin d → ℝ),
          genIncompleteBeta u v (1 - z) = 1 := by
        rintro _ rfl u v
        exact genIncompleteBeta_zero u v (1 - z)
      exact hzero _ (by omega) _ _
    rw [hemp, mul_one]
    congr 1
  rw [h0, hlast] at hsum
  simp only [Fin.val_succ, Fin.val_castSucc] at hsum ⊢
  rw [hsum]
  ac_rfl

private def monoPrefix (n k : ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i.1 < k → j.1 < k → i ≤ j → x i ≤ x j

private def strictAntiSuffix (n k : ℕ) (x : Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, k ≤ i.1 → k ≤ j.1 → i < j → x j < x i

private lemma monoPrefix_iff_monotone {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    monoPrefix n k x ↔ Monotone (fun i : Fin k ↦ x ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) := by
  refine ⟨fun h i j hij ↦ h _ _ i.2 j.2 hij, fun h i j hi hj hij ↦ ?_⟩
  exact h (show (⟨i.1, hi⟩ : Fin k) ≤ ⟨j.1, hj⟩ from hij)

private lemma strictAntiSuffix_iff_strictMono {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    strictAntiSuffix n k x ↔
      StrictMono (fun i : Fin (n - k) ↦ x ⟨n - 1 - i.1, by omega⟩) := by
  refine ⟨fun h i j hij ↦ ?_, fun h i j hi hj hij ↦ ?_⟩
  · have hi' := i.isLt; have hj' := j.isLt
    have h1 : n - 1 - j.1 < n := by omega
    have h2 : n - 1 - i.1 < n := by omega
    exact h ⟨n - 1 - j.1, h1⟩ ⟨n - 1 - i.1, h2⟩ (by dsimp only; omega) (by dsimp only; omega)
      (Fin.mk_lt_mk.mpr (by omega))
  · have hi' := i.isLt; have hj' := j.isLt
    have h1 : n - 1 - j.1 < n - k := by omega
    have h2 : n - 1 - i.1 < n - k := by omega
    have hlt := h (show (⟨n - 1 - j.1, h1⟩ : Fin (n - k)) < ⟨n - 1 - i.1, h2⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    convert hlt using 2 <;> (apply Fin.ext; dsimp only; omega)

private lemma monoPrefix_cons_zero {m : ℕ} (x₀ : ℝ) (x' : Fin (m + 1) → ℝ) :
    monoPrefix (m + 2) 0 (Fin.cons x₀ x') := by
  intro i _ hi; omega

private lemma monoPrefix_cons_one {m : ℕ} (x₀ : ℝ) (x' : Fin (m + 1) → ℝ) :
    monoPrefix (m + 2) 1 (Fin.cons x₀ x') := by
  intro i j hi hj _
  have : i = j := Fin.ext (by omega)
  subst this; exact le_rfl

private lemma monoPrefix_cons_add_two {m k : ℕ} (x₀ : ℝ) (x' : Fin (m + 1) → ℝ) :
    monoPrefix (m + 2) (k + 2) (Fin.cons x₀ x') ↔
      x₀ ≤ x' 0 ∧ monoPrefix (m + 1) (k + 1) x' := by
  constructor
  · intro h
    refine ⟨?_, fun i j hi hj hij ↦ ?_⟩
    · simpa using h 0 1 (by simp) (by simp) (Fin.zero_le 1)
    · simpa using h i.succ j.succ (by simp; omega) (by simp; omega) (Fin.succ_le_succ_iff.mpr hij)
  · rintro ⟨h01, h'⟩ i j hi hj hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact le_rfl
      | succ j' =>
        have hj' : j'.1 < k + 1 := by simp at hj; omega
        have hstep : x' 0 ≤ x' j' := h' 0 j' (by simp) hj' (Fin.zero_le j')
        simpa using h01.trans hstep
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt.mpr (Fin.zero_le _)).elim
      | succ j' =>
        have hi' : i'.1 < k + 1 := by simp at hi; omega
        have hj' : j'.1 < k + 1 := by simp at hj; omega
        simpa using h' i' j' hi' hj' (Fin.succ_le_succ_iff.mp hij)

private lemma strictAntiSuffix_cons_zero {m : ℕ} (x₀ : ℝ) (x' : Fin (m + 1) → ℝ) :
    strictAntiSuffix (m + 2) 0 (Fin.cons x₀ x') ↔
      x' 0 < x₀ ∧ strictAntiSuffix (m + 1) 0 x' := by
  constructor
  · intro h
    refine ⟨?_, fun i j _ _ hij ↦ ?_⟩
    · simpa using h 0 1 (by simp) (by simp) Fin.zero_lt_one
    · simpa using h i.succ j.succ (by simp) (by simp) (Fin.succ_lt_succ_iff.mpr hij)
  · rintro ⟨h10, h'⟩ i j _ _ hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j' =>
        cases j' using Fin.cases with
        | zero => simpa using h10
        | succ j'' =>
          have hstep : x' j''.succ < x' 0 := h' 0 j''.succ (by simp) (by simp) (Fin.succ_pos _)
          simpa using hstep.trans h10
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt.mpr (Fin.zero_le _)).elim
      | succ j' =>
        simpa using h' i' j' (by simp) (by simp) (Fin.succ_lt_succ_iff.mp hij)

private lemma strictAntiSuffix_cons_succ {m k : ℕ} (x₀ : ℝ) (x' : Fin (m + 1) → ℝ) :
    strictAntiSuffix (m + 2) (k + 1) (Fin.cons x₀ x') ↔
      strictAntiSuffix (m + 1) k x' := by
  constructor
  · intro h i j hi hj hij
    simpa using h i.succ j.succ (by simp; omega) (by simp; omega) (Fin.succ_lt_succ_iff.mpr hij)
  · intro h i j hi hj hij
    cases i using Fin.cases with
    | zero => simp at hi
    | succ i' =>
      cases j using Fin.cases with
      | zero => simp at hj
      | succ j' =>
        have hi' : k ≤ i'.1 := by simp at hi; omega
        have hj' : k ≤ j'.1 := by simp at hj; omega
        simpa using h i' j' hi' hj' (Fin.succ_lt_succ_iff.mp hij)

/-- Alternating indicator identity on $\mathbb{R}^n$ for $n \ge 1$ (Equation
`indicator_identity`):
$\sum_{k=0}^n (-1)^k \mathbf{1}_{\{x_1 \le \dots \le x_k\}}
\mathbf{1}_{\{x_n < \dots < x_{k+1}\}} = 0$. -/
theorem alternating_simplex_indicator_sum {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    ∑ k : Fin (n + 1),
      (-1 : ℝ) ^ (k : ℕ) *
        Set.indicator {y : Fin n → ℝ | Monotone (fun i : Fin k.1 ↦ y ⟨i.1, by omega⟩)} 1 x *
        Set.indicator
          {y : Fin n → ℝ | StrictMono (fun i : Fin (n - k.1) ↦ y ⟨n - 1 - i.1, by omega⟩)}
          1 x = 0 := by
  classical
  have hrewrite : ∀ (m : ℕ) (y : Fin (m + 1) → ℝ),
      (∑ k : Fin (m + 2),
        (-1 : ℝ) ^ (k : ℕ) *
          Set.indicator {z : Fin (m + 1) → ℝ |
            Monotone (fun i : Fin k.1 ↦ z ⟨i.1, by omega⟩)} 1 y *
          Set.indicator {z : Fin (m + 1) → ℝ |
            StrictMono (fun i : Fin (m + 1 - k.1) ↦ z ⟨m + 1 - 1 - i.1, by omega⟩)} 1 y) =
      ∑ k : Fin (m + 2),
        (-1 : ℝ) ^ (k : ℕ) *
          (if monoPrefix (m + 1) k.1 y then (1 : ℝ) else 0) *
          (if strictAntiSuffix (m + 1) k.1 y then (1 : ℝ) else 0) := by
    intro m y
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := Nat.le_of_lt_succ k.isLt
    simp only [Set.indicator_apply, Pi.one_apply, mem_ofPred_eq,
      monoPrefix_iff_monotone hk y, strictAntiSuffix_iff_strictMono hk y]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [hrewrite m x]
  induction m with
  | zero =>
    rw [Fin.sum_univ_two]
    have hm0 : monoPrefix 1 0 x := fun i _ hi ↦ by omega
    have hs0 : strictAntiSuffix 1 0 x := fun i j _ _ hij ↦ by
      fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
    have hm1 : monoPrefix 1 1 x := fun i j _ _ _ ↦ by
      fin_cases i; fin_cases j; exact le_rfl
    have hs1 : strictAntiSuffix 1 1 x := fun i _ hi ↦ by omega
    simp [hm0, hs0, hm1, hs1]
  | succ m ih =>
    let x₀ : ℝ := x 0
    let x' : Fin (m + 1) → ℝ := fun i ↦ x i.succ
    have hx_eq : x = Fin.cons x₀ x' := by
      ext i; cases i using Fin.cases <;> rfl
    rw [hx_eq]
    have h_ih := ih (by omega) x'
    let indLe : ℝ := if x₀ ≤ x' 0 then 1 else 0
    rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_succ]
    have h1_le : monoPrefix (m + 1 + 1) 1 (Fin.cons x₀ x') := monoPrefix_cons_one x₀ x'
    have hhead :
        (-1 : ℝ) ^ (0 : Fin (m + 3)).1 *
          (if monoPrefix (m + 1 + 1) (0 : Fin (m + 3)).1 (Fin.cons x₀ x') then 1 else 0) *
          (if strictAntiSuffix (m + 1 + 1) (0 : Fin (m + 3)).1 (Fin.cons x₀ x') then 1 else 0) +
        (-1 : ℝ) ^ ((0 : Fin (m + 2)).succ : ℕ) *
          (if monoPrefix (m + 1 + 1) (0 : Fin (m + 2)).succ.1 (Fin.cons x₀ x') then 1 else 0) *
          (if strictAntiSuffix (m + 1 + 1) (0 : Fin (m + 2)).succ.1 (Fin.cons x₀ x')
            then 1 else 0) =
        -indLe *
          ((-1 : ℝ) ^ (0 : ℕ) *
            (if monoPrefix (m + 1) 0 x' then 1 else 0) *
            (if strictAntiSuffix (m + 1) 0 x' then 1 else 0)) := by
      simp only [Fin.val_zero, Fin.val_succ, pow_zero, neg_mul, one_mul,
        monoPrefix_cons_zero, h1_le, strictAntiSuffix_cons_zero,
        strictAntiSuffix_cons_succ, ↓reduceIte, indLe]
      have hm0' : monoPrefix (m + 1) 0 x' := fun i _ hi ↦ by omega
      simp only [hm0', ↓reduceIte]
      by_cases hs' : strictAntiSuffix (m + 1) 0 x' <;> by_cases h01 : x₀ ≤ x' 0 <;>
        simp [hs', h01, not_lt.mpr, lt_of_not_ge]
    have htail :
        (∑ j : Fin (m + 1),
          (-1 : ℝ) ^ (j.succ.succ : ℕ) *
            (if monoPrefix (m + 1 + 1) j.succ.succ.1 (Fin.cons x₀ x') then 1 else 0) *
            (if strictAntiSuffix (m + 1 + 1) j.succ.succ.1 (Fin.cons x₀ x') then 1 else 0)) =
        -indLe *
          (∑ j : Fin (m + 1),
            (-1 : ℝ) ^ (j.succ : ℕ) *
              (if monoPrefix (m + 1) j.succ.1 x' then 1 else 0) *
              (if strictAntiSuffix (m + 1) j.succ.1 x' then 1 else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hpow : (-1 : ℝ) ^ (j.1 + 1 + 1) = -((-1 : ℝ) ^ (j.1 + 1)) := by
        rw [pow_succ]; ring
      simp only [Fin.val_succ, monoPrefix_cons_add_two, strictAntiSuffix_cons_succ, hpow, indLe]
      by_cases h01 : x₀ ≤ x' 0 <;>
        by_cases hm' : monoPrefix (m + 1) (j.1 + 1) x' <;>
        by_cases hs' : strictAntiSuffix (m + 1) (j.1 + 1) x' <;>
        simp [h01, hm', hs']
    rw [← add_assoc, hhead, htail, ← mul_add]
    have h0 := h_ih hrewrite
    rw [Fin.sum_univ_succ] at h0
    have hm0' : monoPrefix (m + 1) 0 x' := fun i _ hi ↦ by omega
    have hsum_ih :
        ((-1 : ℝ) ^ (0 : ℕ) *
            (if monoPrefix (m + 1) 0 x' then 1 else 0) *
            (if strictAntiSuffix (m + 1) 0 x' then 1 else 0)) +
          (∑ j : Fin (m + 1),
            (-1 : ℝ) ^ (j.succ : ℕ) *
              (if monoPrefix (m + 1) j.succ.1 x' then 1 else 0) *
              (if strictAntiSuffix (m + 1) j.succ.1 x' then 1 else 0)) = 0 := by
      simp only [Fin.val_zero, Fin.val_succ, pow_zero, hm0', ↓reduceIte, one_mul] at h0 ⊢
      exact h0
    rw [hsum_ih, mul_zero]

private lemma strictMono_rev_ae_eq_monotone (k : ℕ) (z : ℝ) :
    {w : Fin k → ℝ |
      (∀ j, 0 ≤ w j) ∧ StrictMono (fun i : Fin k ↦ w (Fin.rev i)) ∧ (∀ j, w j ≤ z)}
      =ᵐ[volume]
      {w : Fin k → ℝ |
        (∀ j, 0 ≤ w j) ∧ Monotone (fun i : Fin k ↦ w (Fin.rev i)) ∧ (∀ j, w j ≤ z)} := by
  have hdiff :
      {w : Fin k → ℝ |
        (∀ j, 0 ≤ w j) ∧ Monotone (fun i : Fin k ↦ w (Fin.rev i)) ∧ (∀ j, w j ≤ z)} \
      {w : Fin k → ℝ |
        (∀ j, 0 ≤ w j) ∧ StrictMono (fun i : Fin k ↦ w (Fin.rev i)) ∧ (∀ j, w j ≤ z)} ⊆
      ⋃ p : {p : Fin k × Fin k // p.1 ≠ p.2}, {w : Fin k → ℝ | w p.1.1 = w p.1.2} := by
    intro w ⟨⟨h0, hmono, hz⟩, hnot⟩
    simp only [mem_ofPred_eq, not_and_or, StrictMono, not_forall, not_lt] at hnot
    rcases hnot with ⟨j, hj⟩ | ⟨i, j, hij, hle⟩ | ⟨j, hj⟩
    · exact absurd (h0 j) hj
    · have heq : w (Fin.rev i) = w (Fin.rev j) := le_antisymm (hmono hij.le) hle
      refine mem_iUnion.mpr ⟨⟨(Fin.rev i, Fin.rev j), ?_⟩, heq⟩
      intro hrev
      exact hij.ne (Fin.rev_injective hrev)
    · exact absurd (hz j) hj
  have hnull : volume (⋃ p : {p : Fin k × Fin k // p.1 ≠ p.2},
      {w : Fin k → ℝ | w p.1.1 = w p.1.2}) = 0 := by
    refine measure_iUnion_null fun p ↦ ?_
    rcases k with _ | k'
    · exact Fin.elim0 p.1.1
    · obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq p.2.symm
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) ↦ ℝ) p.1.1
      have he := volume_preserving_piFinSuccAbove (fun _ : Fin (k' + 1) ↦ ℝ) p.1.1
      have hm_diag : MeasurableSet {q : ℝ × (Fin k' → ℝ) | q.1 = q.2 j₀} :=
        measurableSet_eq_fun measurable_fst ((measurable_pi_apply j₀).comp measurable_snd)
      have hpre : e ⁻¹' {q : ℝ × (Fin k' → ℝ) | q.1 = q.2 j₀} =
          {w : Fin (k' + 1) → ℝ | w p.1.1 = w p.1.2} := by
        ext w
        simp only [mem_preimage, mem_ofPred_eq, e, MeasurableEquiv.piFinSuccAbove_apply,
          Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply, hj₀]
      rw [← hpre, he.measure_preimage hm_diag.nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_apply hm_diag]
      refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun u ↦ ?_)
      have heq : {a : Fin k' → ℝ | u = a j₀} = {w : Fin k' → ℝ | w j₀ = u} := by
        ext w; simp [eq_comm]
      change volume {a : Fin k' → ℝ | u = a j₀} = 0
      rw [heq]
      exact volume_coord_eq_zero k' j₀ u
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with w hw
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2.monotone, h3⟩, fun h ↦ ?_⟩
  by_contra hnot
  exact hw (hdiff ⟨h, hnot⟩)

/-- Alternating generalized incomplete beta sum identity (Proposition `Proposition1`(iii), Equation
`B_sum_identity2`): for $n \ge 1$ and $z \in [0, 1]$,
$\sum_{k=0}^n (-1)^k B(a_1, \dots, a_k; b_1, \dots, b_k \mid z)
B(a_n, \dots, a_{k+1}; b_n, \dots, b_{k+1} \mid z) = 0$. -/
theorem genIncompleteBeta_sum_symm2 {n : ℕ} (hn : 1 ≤ n) {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    ∑ k : Fin (n + 1),
      (-1 : ℝ) ^ (k : ℕ) *
        genIncompleteBeta (prefixParams a k.1 (Nat.le_of_lt_succ k.isLt))
          (prefixParams b k.1 (Nat.le_of_lt_succ k.isLt)) z *
        genIncompleteBeta (revSuffixParams a k.1 (Nat.le_of_lt_succ k.isLt))
          (revSuffixParams b k.1 (Nat.le_of_lt_succ k.isLt)) z = 0 := by
  let B : Set (Fin n → ℝ) := Set.pi Set.univ fun _ : Fin n ↦ Set.Icc 0 z
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hint_B : IntegrableOn (genBetaIntegrand a b) B := by
    refine (integrableOn_genBetaIntegrand_pi_Icc ha hb).mono_set ?_
    intro x hx i _
    exact ⟨(hx i (mem_univ i)).1, (hx i (mem_univ i)).2.trans hz.2⟩
  let M_of : Fin (n + 1) → Set (Fin n → ℝ) := fun k ↦
    {y : Fin n → ℝ | Monotone (fun i : Fin k.1 ↦ y ⟨i.1, by omega⟩)}
  let R_of : Fin (n + 1) → Set (Fin n → ℝ) := fun k ↦
    {y : Fin n → ℝ | StrictMono (fun i : Fin (n - k.1) ↦ y ⟨n - 1 - i.1, by omega⟩)}
  have hM_meas : ∀ k : Fin (n + 1), MeasurableSet (M_of k) := by
    intro k
    have heq : M_of k = ⋂ i : Fin k.1, ⋂ j : Fin k.1,
        {y : Fin n → ℝ | i ≤ j → y ⟨i.1, by omega⟩ ≤ y ⟨j.1, by omega⟩} := by
      ext y; simp [M_of, Monotone]
    rw [heq]
    exact MeasurableSet.iInter fun i : Fin k.1 ↦ MeasurableSet.iInter fun j : Fin k.1 ↦
      measurableSet_imp_le
        (measurable_pi_apply (⟨i.1, by omega⟩ : Fin n))
        (measurable_pi_apply (⟨j.1, by omega⟩ : Fin n)) (i ≤ j)
  have hR_meas : ∀ k : Fin (n + 1), MeasurableSet (R_of k) := by
    intro k
    have heq : R_of k = ⋂ i : Fin (n - k.1), ⋂ j : Fin (n - k.1),
        {y : Fin n → ℝ | i < j → y ⟨n - 1 - i.1, by omega⟩ < y ⟨n - 1 - j.1, by omega⟩} := by
      ext y; simp [R_of, StrictMono]
    rw [heq]
    exact MeasurableSet.iInter fun i : Fin (n - k.1) ↦ MeasurableSet.iInter fun j : Fin (n - k.1) ↦
      measurableSet_imp_lt
        (measurable_pi_apply (⟨n - 1 - i.1, by omega⟩ : Fin n))
        (measurable_pi_apply (⟨n - 1 - j.1, by omega⟩ : Fin n)) (i < j)
  have hterm : ∀ k : Fin (n + 1),
      (-1 : ℝ) ^ (k : ℕ) *
        genIncompleteBeta (prefixParams a k.1 (Nat.le_of_lt_succ k.isLt))
          (prefixParams b k.1 (Nat.le_of_lt_succ k.isLt)) z *
        genIncompleteBeta (revSuffixParams a k.1 (Nat.le_of_lt_succ k.isLt))
          (revSuffixParams b k.1 (Nat.le_of_lt_succ k.isLt)) z =
      ∫ x in B,
        genBetaIntegrand a b x *
          ((-1 : ℝ) ^ (k : ℕ) *
            Set.indicator (M_of k) 1 x *
            Set.indicator (R_of k) 1 x) := by
    intro k
    let hm := Nat.le_of_lt_succ k.isLt
    let S₁ := orderedSimplexUpTo k.1 z
    let S₂ := {w : Fin (n - k.1) → ℝ |
      (∀ j, 0 ≤ w j) ∧ StrictMono (fun i : Fin (n - k.1) ↦ w (Fin.rev i)) ∧ (∀ j, w j ≤ z)}
    let S₂' := {w : Fin (n - k.1) → ℝ |
      (∀ j, 0 ≤ w j) ∧ Monotone (fun i : Fin (n - k.1) ↦ w (Fin.rev i)) ∧ (∀ j, w j ≤ z)}
    have hS₂_meas : MeasurableSet S₂ := by
      have heq : S₂ = (⋂ j : Fin (n - k.1), {w : Fin (n - k.1) → ℝ | 0 ≤ w j}) ∩
          ((⋂ i : Fin (n - k.1), ⋂ j : Fin (n - k.1),
            {w : Fin (n - k.1) → ℝ | i < j → w (Fin.rev i) < w (Fin.rev j)}) ∩
           (⋂ j : Fin (n - k.1), {w : Fin (n - k.1) → ℝ | w j ≤ z})) := by
        ext w; simp [S₂, StrictMono]
      rw [heq]
      exact (MeasurableSet.iInter fun j ↦
          measurableSet_le measurable_const (measurable_pi_apply j)).inter
        ((MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
          measurableSet_imp_lt (measurable_pi_apply (Fin.rev i))
            (measurable_pi_apply (Fin.rev j)) (i < j)).inter
        (MeasurableSet.iInter fun j ↦ measurableSet_le (measurable_pi_apply j) measurable_const))
    have hpre : (splitCoordEquiv n k.1 hm) ⁻¹' (S₁ ×ˢ S₂) = B ∩ (M_of k ∩ R_of k) := by
      ext x
      simp only [mem_preimage, mem_prod, S₁, S₂, M_of, R_of, B, mem_orderedSimplexUpTo_iff,
        mem_ofPred_eq, mem_univ_pi, mem_Icc, mem_inter_iff, splitCoordEquiv_apply_fst,
        splitCoordEquiv_apply_snd]
      refine ⟨fun ⟨⟨hy0, hymono, hyz⟩, ⟨hw0, hwmono, hwz⟩⟩ ↦ ⟨fun idx ↦ ?_, hymono, ?_⟩,
        fun ⟨hB, hymono, hwmono⟩ ↦ ⟨⟨fun i ↦ (hB _).1, hymono, fun i ↦ (hB _).2⟩,
          ⟨fun j ↦ (hB _).1, ?_, fun j ↦ (hB _).2⟩⟩⟩
      · by_cases h : idx.1 < k.1
        · exact ⟨hy0 ⟨idx.1, h⟩, hyz ⟨idx.1, h⟩⟩
        · have hw0j := hw0 ⟨idx.1 - k.1, by omega⟩
          have hwzj := hwz ⟨idx.1 - k.1, by omega⟩
          have hidx : (⟨k.1 + (idx.1 - k.1), by omega⟩ : Fin n) = idx := by ext; dsimp only; omega
          rw [hidx] at hw0j hwzj
          exact ⟨hw0j, hwzj⟩
      · intro i j hij
        have hlt := hwmono hij
        convert hlt using 2 <;>
          (dsimp only; congr 1; apply Fin.ext; dsimp
           have := i.isLt; have := j.isLt; have := k.isLt; omega)
      · intro i j hij
        have hlt := hwmono hij
        convert hlt using 2 <;>
          (dsimp only; congr 1; apply Fin.ext; dsimp
           have := i.isLt; have := j.isLt; have := k.isLt; omega)
    have hrev := volume_preserving_arrowCongr'
      (α₁ := Fin (n - k.1)) (α₂ := Fin (n - k.1))
      Fin.revPerm (MeasurableEquiv.refl ℝ) (MeasurePreserving.id volume)
    have hrev_apply : ∀ (w : Fin (n - k.1) → ℝ) (i : Fin (n - k.1)),
        (MeasurableEquiv.arrowCongr' (α₁ := Fin (n - k.1)) (α₂ := Fin (n - k.1))
          Fin.revPerm (MeasurableEquiv.refl ℝ)) w i = w (Fin.rev i) := by
      intro w i
      simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr', Equiv.arrowCongr]
    have hrev_pre : (MeasurableEquiv.arrowCongr'
        (α₁ := Fin (n - k.1)) (α₂ := Fin (n - k.1)) Fin.revPerm (MeasurableEquiv.refl ℝ)) ⁻¹'
        orderedSimplexUpTo (n - k.1) z = S₂' := by
      ext w
      simp only [mem_preimage, mem_orderedSimplexUpTo_iff, S₂', mem_ofPred_eq, hrev_apply]
      exact ⟨fun ⟨h0, hm, hz'⟩ ↦ ⟨fun j ↦ by simpa using h0 (Fin.rev j), hm,
        fun j ↦ by simpa using hz' (Fin.rev j)⟩,
        fun ⟨h0, hm, hz'⟩ ↦ ⟨fun i ↦ h0 _, hm, fun i ↦ hz' _⟩⟩
    have hS₂'_meas : MeasurableSet S₂' := by
      rw [← hrev_pre]
      exact hrev.measurable (measurableSet_orderedSimplexUpTo _ _)
    have hsecond :
        ∫ w in S₂,
          genBetaIntegrand (fun j : Fin (n - k.1) ↦ a ⟨k.1 + j.1, by omega⟩)
            (fun j : Fin (n - k.1) ↦ b ⟨k.1 + j.1, by omega⟩) w =
          genIncompleteBeta (revSuffixParams a k.1 hm) (revSuffixParams b k.1 hm) z := by
      let erev := MeasurableEquiv.arrowCongr'
        (α₁ := Fin (n - k.1)) (α₂ := Fin (n - k.1)) Fin.revPerm (MeasurableEquiv.refl ℝ)
      rw [setIntegral_congr_set (strictMono_rev_ae_eq_monotone (n - k.1) z),
        genIncompleteBeta_def,
        ← hrev.setIntegral_preimage_emb erev.measurableEmbedding
          (fun w : Fin (n - k.1) → ℝ ↦
            genBetaIntegrand (revSuffixParams a k.1 hm) (revSuffixParams b k.1 hm) w)
          (orderedSimplexUpTo (n - k.1) z), hrev_pre]
      refine setIntegral_congr_fun hS₂'_meas fun w _ ↦ ?_
      simp only [genBetaIntegrand_def, revSuffixParams_apply, hrev_apply]
      rw [← Equiv.prod_comp Fin.revPerm]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi := i.isLt
      simp only [Fin.revPerm_apply, Fin.val_rev]
      refine congrArg₂ (· * ·)
        (congrArg (fun idx ↦ w i.rev ^ (a idx - 1)) (Fin.ext (by dsimp only; omega)))
        (congrArg (fun idx ↦ (1 - w i.rev) ^ (b idx - 1)) (Fin.ext (by dsimp only; omega)))
    have hprod_int :
        genIncompleteBeta (prefixParams a k.1 hm) (prefixParams b k.1 hm) z *
          genIncompleteBeta (revSuffixParams a k.1 hm) (revSuffixParams b k.1 hm) z =
        ∫ x in B ∩ (M_of k ∩ R_of k), genBetaIntegrand a b x := by
      have hrew : ∫ x in (splitCoordEquiv n k.1 hm) ⁻¹' (S₁ ×ˢ S₂), genBetaIntegrand a b x =
          ∫ x in (splitCoordEquiv n k.1 hm) ⁻¹' (S₁ ×ˢ S₂),
            genBetaIntegrand a b ((splitCoordEquiv n k.1 hm).symm (splitCoordEquiv n k.1 hm x)) :=
        setIntegral_congr_fun ((splitCoordEquiv n k.1 hm).measurable
          ((measurableSet_orderedSimplexUpTo k.1 z).prod hS₂_meas)) (fun x _ ↦ by simp)
      rw [← hpre, hrew, ← setIntegral_map_equiv (splitCoordEquiv n k.1 hm)
        (fun p ↦ genBetaIntegrand a b ((splitCoordEquiv n k.1 hm).symm p)) (S₁ ×ˢ S₂),
        (volume_preserving_splitCoordEquiv n k.1 hm).map_eq, Measure.volume_eq_prod]
      have hcongr : ∀ p ∈ S₁ ×ˢ S₂,
          genBetaIntegrand a b ((splitCoordEquiv n k.1 hm).symm p) =
            genBetaIntegrand (prefixParams a k.1 hm) (prefixParams b k.1 hm) p.1 *
              genBetaIntegrand (fun j : Fin (n - k.1) ↦ a ⟨k.1 + j.1, by omega⟩)
                (fun j : Fin (n - k.1) ↦ b ⟨k.1 + j.1, by omega⟩) p.2 := by
        rintro ⟨y, w⟩ _; exact genBetaIntegrand_splitCoordEquiv_symm hm a b y w
      rw [setIntegral_congr_fun (μ := volume.prod volume)
          ((measurableSet_orderedSimplexUpTo k.1 z).prod hS₂_meas) hcongr,
        setIntegral_prod_mul, ← genIncompleteBeta_def, hsecond]
    rw [mul_assoc, hprod_int, ← integral_const_mul,
      ← setIntegral_indicator ((hM_meas k).inter (hR_meas k))]
    refine setIntegral_congr_fun hB_meas fun x _ ↦ ?_
    by_cases hxM : x ∈ M_of k <;> by_cases hxR : x ∈ R_of k
    · have hxMR : x ∈ M_of k ∩ R_of k := ⟨hxM, hxR⟩
      simp [Set.indicator_of_mem hxMR, Set.indicator_of_mem hxM, Set.indicator_of_mem hxR]
      ring
    · have hxMR : x ∉ M_of k ∩ R_of k := fun h ↦ hxR h.2
      simp [Set.indicator_of_notMem hxMR, Set.indicator_of_notMem hxR]
    · have hxMR : x ∉ M_of k ∩ R_of k := fun h ↦ hxM h.1
      simp [Set.indicator_of_notMem hxMR, Set.indicator_of_notMem hxM]
    · have hxMR : x ∉ M_of k ∩ R_of k := fun h ↦ hxM h.1
      simp [Set.indicator_of_notMem hxMR, Set.indicator_of_notMem hxM]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ (fun k _ ↦ ?_)]
  · have hzero : (fun x : Fin n → ℝ ↦
        ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))),
          genBetaIntegrand a b x *
            ((-1 : ℝ) ^ (k : ℕ) *
              Set.indicator (M_of k) 1 x *
              Set.indicator (R_of k) 1 x)) = fun _ ↦ 0 := by
      ext x
      rw [← Finset.mul_sum]
      have halt := alternating_simplex_indicator_sum hn x
      dsimp only [M_of, R_of]
      rw [halt, mul_zero]
    rw [hzero, integral_zero]
  · refine Integrable.congr
        ((hint_B.const_mul ((-1 : ℝ) ^ (k : ℕ))).indicator ((hM_meas k).inter (hR_meas k)))
        (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hxM : x ∈ M_of k <;> by_cases hxR : x ∈ R_of k
    · have hxMR : x ∈ M_of k ∩ R_of k := ⟨hxM, hxR⟩
      simp [Set.indicator_of_mem hxMR, Set.indicator_of_mem hxM, Set.indicator_of_mem hxR]
      ring
    · have hxMR : x ∉ M_of k ∩ R_of k := fun h ↦ hxR h.2
      simp [Set.indicator_of_notMem hxMR, Set.indicator_of_notMem hxR]
    · have hxMR : x ∉ M_of k ∩ R_of k := fun h ↦ hxM h.1
      simp [Set.indicator_of_notMem hxMR, Set.indicator_of_notMem hxM]
    · have hxMR : x ∉ M_of k ∩ R_of k := fun h ↦ hxM h.1
      simp [Set.indicator_of_notMem hxMR, Set.indicator_of_notMem hxM]

/-- Recursive integral identity for the generalized incomplete beta function (Proposition
`Proposition1`(iv), Equation `B_integral_identity`):
$B(a_1, \dots, a_{n+1}; b_1, \dots, b_{n+1} \mid z) = \int_0^z x^{a_{n+1} - 1}(1 - x)^{b_{n+1} - 1}
B(a_1, \dots, a_n; b_1, \dots, b_n \mid x)\,dx$. -/
theorem genIncompleteBeta_succ_eq_integral {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    genIncompleteBeta a b z =
      ∫ x in (0 : ℝ)..z,
        x ^ (a (Fin.last n) - 1) * (1 - x) ^ (b (Fin.last n) - 1) *
          genIncompleteBeta (fun i : Fin n ↦ a i.castSucc)
            (fun i : Fin n ↦ b i.castSucc) x := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  let S : Set (ℝ × (Fin n → ℝ)) :=
    {p | p.1 ∈ Set.Ioo 0 z ∧ p.2 ∈ orderedSimplexUpTo n p.1}
  have hS_meas : MeasurableSet S := by
    have heq : S = (Prod.fst ⁻¹' Set.Ioo 0 z) ∩
        ((⋂ i : Fin n, {p : ℝ × (Fin n → ℝ) | 0 ≤ p.2 i}) ∩
         (⋂ i : Fin n, ⋂ j : Fin n, {p : ℝ × (Fin n → ℝ) | i ≤ j → p.2 i ≤ p.2 j}) ∩
         (⋂ i : Fin n, {p : ℝ × (Fin n → ℝ) | p.2 i ≤ p.1})) := by
      ext p
      simp only [S, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_orderedSimplexUpTo_iff,
        mem_iInter]
      tauto
    rw [heq]
    refine (measurableSet_Ioo.preimage measurable_fst).inter
      (((MeasurableSet.iInter fun i : Fin n ↦
        measurableSet_le measurable_const
          ((measurable_pi_apply i).comp measurable_snd)).inter
        (MeasurableSet.iInter fun i : Fin n ↦ MeasurableSet.iInter fun j : Fin n ↦
          measurableSet_imp_le
            ((measurable_pi_apply i).comp measurable_snd)
            ((measurable_pi_apply j).comp measurable_snd) (i ≤ j))).inter
        (MeasurableSet.iInter fun i : Fin n ↦
          measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
            measurable_fst))
  have hae : e ⁻¹' S =ᵐ[volume] orderedSimplexUpTo (n + 1) z := by
    have hdiff : orderedSimplexUpTo (n + 1) z \ (e ⁻¹' S) ⊆
        {t : Fin (n + 1) → ℝ | t (Fin.last n) = 0} ∪
          {t : Fin (n + 1) → ℝ | t (Fin.last n) = z} := by
      intro t ⟨ht, hnot⟩
      simp only [mem_preimage, S, mem_ofPred_eq, mem_Ioo, mem_orderedSimplexUpTo_iff,
        e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
        Monotone, Fin.removeNth_apply, Fin.succAbove_last, not_and_or, not_lt] at hnot
      rcases hnot with (h0 | h1) | h2 | h3 | h4
      · exact Or.inl (le_antisymm h0 (ht.1 (Fin.last n)))
      · exact Or.inr (le_antisymm (ht.2.2 (Fin.last n)) h1)
      · exact absurd (fun i : Fin n ↦ ht.1 i.castSucc) h2
      · exact absurd (fun (i j : Fin n) (hij : i ≤ j) ↦
          ht.2.1 (Fin.castSucc_le_castSucc_iff.mpr hij)) h3
      · exact absurd (fun i : Fin n ↦ ht.2.1 (Fin.le_last i.castSucc)) h4
    have hsub : e ⁻¹' S ⊆ orderedSimplexUpTo (n + 1) z := by
      intro t ht
      simp only [mem_preimage, S, mem_ofPred_eq, mem_Ioo, mem_orderedSimplexUpTo_iff,
        e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
        Fin.removeNth_apply, Fin.succAbove_last] at ht
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · cases i using Fin.lastCases with
        | last => exact ht.1.1.le
        | cast i' => exact ht.2.1 i'
      · cases j using Fin.lastCases with
        | last =>
          cases i using Fin.lastCases with
          | last => exact le_rfl
          | cast i' => exact ht.2.2.2 i'
        | cast j' =>
          cases i using Fin.lastCases with
          | last => exact absurd hij (not_le.mpr (Fin.castSucc_lt_last j'))
          | cast i' =>
            simpa [Fin.removeNth_apply] using ht.2.2.1 (Fin.castSucc_le_castSucc_iff.mp hij)
      · cases i using Fin.lastCases with
        | last => exact ht.1.2.le
        | cast i' => exact (ht.2.2.2 i').trans ht.1.2.le
    have hnull : volume ({t : Fin (n + 1) → ℝ | t (Fin.last n) = 0} ∪
        {t : Fin (n + 1) → ℝ | t (Fin.last n) = z}) = 0 :=
      measure_union_null (volume_coord_eq_zero (n + 1) (Fin.last n) 0)
        (volume_coord_eq_zero (n + 1) (Fin.last n) z)
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
    exact ⟨fun h ↦ hsub h, fun h ↦ by by_contra hnot; exact ht (hdiff ⟨h, hnot⟩)⟩
  have hint_pre : IntegrableOn (genBetaIntegrand a b) (e ⁻¹' S) :=
    (integrableOn_genBetaIntegrand_orderedSimplexUpTo ha hb hz).congr_set_ae hae
  have hint_pre' : IntegrableOn ((fun p : ℝ × (Fin n → ℝ) ↦ genBetaIntegrand a b (e.symm p)) ∘ e)
      (e ⁻¹' S) :=
    hint_pre.congr_fun (fun x _ ↦ by simp) (e.measurable hS_meas)
  have hint_S : IntegrableOn (fun p : ℝ × (Fin n → ℝ) ↦ genBetaIntegrand a b (e.symm p)) S :=
    (he.integrableOn_comp_preimage e.measurableEmbedding).mp hint_pre'
  have hint_prod : Integrable (S.indicator fun p : ℝ × (Fin n → ℝ) ↦
      genBetaIntegrand a b (e.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hint_S.integrable_indicator hS_meas
  have hrew : ∫ x in e ⁻¹' S, genBetaIntegrand a b x =
      ∫ x in e ⁻¹' S, genBetaIntegrand a b (e.symm (e x)) :=
    setIntegral_congr_fun (e.measurable hS_meas) (fun x _ ↦ by simp)
  rw [genIncompleteBeta_def, ← setIntegral_congr_set hae, hrew,
    ← setIntegral_map_equiv e (fun p ↦ genBetaIntegrand a b (e.symm p)) S,
    he.map_eq, Measure.volume_eq_prod]
  have hS_prod : S = (Set.Ioo 0 z ×ˢ Set.univ) ∩ S := by ext p; simp [S]
  rw [hS_prod, ← setIntegral_indicator hS_meas,
    setIntegral_prod _ hint_prod.integrableOn,
    intervalIntegral.integral_of_le hz.1, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun (μ := volume) measurableSet_Ioo fun x hx ↦ ?_
  have hsec : ∀ u : Fin n → ℝ,
      S.indicator (fun p : ℝ × (Fin n → ℝ) ↦ genBetaIntegrand a b (e.symm p)) (x, u) =
        (orderedSimplexUpTo n x).indicator
          (fun u ↦ (x ^ (a (Fin.last n) - 1) * (1 - x) ^ (b (Fin.last n) - 1)) *
            genBetaIntegrand (fun i : Fin n ↦ a i.castSucc)
              (fun i : Fin n ↦ b i.castSucc) u) u := by
    intro u
    by_cases hu : u ∈ orderedSimplexUpTo n x
    · have hp : (x, u) ∈ S := ⟨hx, hu⟩
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hu]
      simp [genBetaIntegrand_def, Fin.prod_univ_castSucc, e, mul_comm]
    · have hp : (x, u) ∉ S := fun h ↦ hu h.2
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hu]
  simp_rw [hsec]
  rw [integral_indicator (measurableSet_orderedSimplexUpTo n x), integral_const_mul,
    Measure.restrict_univ, genIncompleteBeta_def]

end Papers.arxiv_2305_00846
