module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahem Yakzan Hasan, Rudra Narayan Padhan,
   "Finite-dimensional nilpotent Lie superalgebras of class two and skew-supersymmetric bilinear
   maps", arXiv:2303.15088, https://arxiv.org/abs/2303.15088. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.15088/README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Heisenberg
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2303_15088.CategoryEquivalenceDefs
public import Papers.arxiv_2303_15088.SuperExteriorMultiplier

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Maximal-Rank $\mathcal{SSKE}$ Objects and Generalized Heisenberg Lie Superalgebras

Formalization of the maximal-rank generalized Heisenberg theorem (`\label{theo49}`, lines 808–810),
its even and odd corollaries (lines 838–840 and 852–854), and a formal counterexample showing that
the unamended even maximal-rank corollary fails at `m = 1, n = 1` in Section 3 of Ibrahem Yakzan
Hasan and Rudra Narayan Padhan, "Finite-dimensional nilpotent Lie superalgebras of class two and
skew-supersymmetric bilinear maps" (`arXiv:2303.15088`).

## Main declarations

- `Papers.«arxiv-2303.15088».isGeneralizedHeisenberg_ofSSKEObj_of_nonDegenerate`
- `Papers.«arxiv-2303.15088».isGeneralizedHeisenberg_ofSSKEObj_of_maxRank` (`\label{theo49}`)
- `Papers.«arxiv-2303.15088».isGeneralizedHeisenberg_ofSSKEObj_of_isEvenSSKE`
- `Papers.«arxiv-2303.15088».isGeneralizedHeisenberg_ofSSKEObj_of_isOddSSKE`
- `Papers.«arxiv-2303.15088».counterexample_evenMaxRank_one_one`
-/

public section

namespace Papers.arxiv_2303_15088

open Superalgebra
open LieSuperalgebra hiding Module Subalgebra Equiv

universe u

private lemma self_eq_zero_of_skew_even {F W : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup W] [Module F W] {w : W}
    (h : w = -(Superalgebra.koszulSign 0 0 • w)) : w = 0 := by
  have h1 : w = -w := by simpa using h
  have h2 : (2 : F) • w = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr h1
  exact (smul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : F))

private lemma f_mem_grading {F : Type u} [Field F] (A : SSKEObj F) {i j : ZMod 2} {x y : A.V}
    (hx : x ∈ A.𝒱 i) (hy : y ∈ A.𝒱 j) : A.f x y ∈ A.𝒲 (i + j) :=
  (isGradingPreservingBilinear_iff.mp A.gradingPreserving) i j x y hx hy

private lemma f_skew {F : Type u} [Field F] (A : SSKEObj F) {i j : ZMod 2} {x y : A.V}
    (hx : x ∈ A.𝒱 i) (hy : y ∈ A.𝒱 j) :
    A.f x y = -(Superalgebra.koszulSign i j • A.f y x) :=
  (isSkewSuperSymmetricBilinear_iff.mp A.skewSuperSymmetric) i j x y hx hy

/-! ### Maximal-rank $\mathcal{SSKE}$ objects and generalized Heisenberg algebras -/

section MaximalRank

private lemma card_fin_lt (m : ℕ) :
    (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).card = Nat.choose m 2 := by
  classical
  have hbij : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2).card =
      ((Finset.univ : Finset (Fin m)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      have hab : a < b := (Finset.mem_filter.mp hp).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab.ne⟩
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      have hab₁ : a₁ < b₁ := (Finset.mem_filter.mp h₁).2
      have hab₂ : a₂ < b₂ := (Finset.mem_filter.mp h₂).2
      have ha₁ : a₁ ∈ ({a₂, b₂} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self a₁ _
      have hb₁ : b₁ ∈ ({a₂, b₂} : Finset (Fin m)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
      have ha₂ : a₂ ∈ ({a₁, b₁} : Finset (Fin m)) := heq.symm ▸ Finset.mem_insert_self a₂ _
      have hb₂ : b₂ ∈ ({a₁, b₁} : Finset (Fin m)) :=
        heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₂)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁ ha₂ hb₂
      have ha : a₁ = a₂ := by rcases ha₁ with rfl | rfl <;> rcases ha₂ with h | h <;> omega
      have hb : b₁ = b₂ := by rcases hb₁ with rfl | rfl <;> rcases hb₂ with h | h <;> omega
      exact Prod.ext ha hb
    · intro s hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

private lemma card_fin_pos_lt (m : ℕ) :
    (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦
      (0 : Fin (m + 1)) < p.1 ∧ p.1 < p.2).card = Nat.choose m 2 := by
  rw [← card_fin_lt m]
  symm
  refine Finset.card_bij (fun p _ ↦ (p.1.succ, p.2.succ)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos _,
      Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hp).2⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.succ_inj.mp h1) (Fin.succ_inj.mp h2)
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha0, hab'⟩ := (Finset.mem_filter.mp hab).2
    refine ⟨(⟨a.1 - 1, by omega⟩, ⟨b.1 - 1, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact Fin.mk_lt_mk.mpr (by have : a.1 < b.1 := hab'; have : 0 < a.1 := ha0; omega)
    · ext <;> simp <;> have : 0 < a.1 := ha0 <;> have : a.1 < b.1 := hab' <;> omega

private lemma card_fin_le (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≤ p.2).card = Nat.choose (n + 1) 2 := by
  rw [← card_fin_lt (n + 1)]
  refine Finset.card_bij (fun p _ ↦ (p.1.castSucc, p.2.succ)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.castSucc_lt_succ_iff.mpr (Finset.mem_filter.mp hp).2⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.castSucc_inj.mp h1) (Fin.succ_inj.mp h2)
  · rintro ⟨a, b⟩ hab
    have hab' : a.1 < b.1 := (Finset.mem_filter.mp hab).2
    refine ⟨(⟨a.1, by omega⟩, ⟨b.1 - 1, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (by omega)⟩, ?_⟩
    ext <;> simp; omega

private lemma card_fin_pos_le (n : ℕ) :
    (Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
      (0 : Fin (n + 1)) < p.1 ∧ p.1 ≤ p.2).card = Nat.choose (n + 1) 2 := by
  rw [← card_fin_le n]
  symm
  refine Finset.card_bij (fun p _ ↦ (p.1.succ, p.2.succ)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos _,
      Fin.succ_le_succ_iff.mpr (Finset.mem_filter.mp hp).2⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.succ_inj.mp h1) (Fin.succ_inj.mp h2)
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha0, hab'⟩ := (Finset.mem_filter.mp hab).2
    have ha0' : 0 < a.1 := ha0
    have hab'' : a.1 ≤ b.1 := hab'
    refine ⟨(⟨a.1 - 1, by omega⟩, ⟨b.1 - 1, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (by omega)⟩, ?_⟩
    ext <;> simp <;> omega

private lemma card_fin_pos_fst (m n : ℕ) :
    (Finset.univ.filter fun p : Fin (m + 1) × Fin n ↦ (0 : Fin (m + 1)) < p.1).card = m * n := by
  have hcard : Fintype.card (Fin m × Fin n) = m * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [← hcard]
  refine (Finset.card_bij (fun p _ ↦ (p.1.succ, p.2))
    (fun ⟨a, b⟩ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos _⟩) ?_ ?_).symm
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.succ_inj.mp h1) h2
  · rintro ⟨a, b⟩ hp
    have ha0 : 0 < a.1 := (Finset.mem_filter.mp hp).2
    refine ⟨(⟨a.1 - 1, by omega⟩, b), Finset.mem_univ _, ?_⟩
    ext <;> simp; omega

private lemma card_fin_pos_snd (m n : ℕ) :
    (Finset.univ.filter fun p : Fin m × Fin (n + 1) ↦ (0 : Fin (n + 1)) < p.2).card = m * n := by
  have hcard : Fintype.card (Fin m × Fin n) = m * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [← hcard]
  refine (Finset.card_bij (fun p _ ↦ (p.1, p.2.succ))
    (fun ⟨a, b⟩ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos _⟩) ?_ ?_).symm
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (Fin.succ_inj.mp h2)
  · rintro ⟨a, b⟩ hp
    have hb0 : 0 < b.1 := (Finset.mem_filter.mp hp).2
    refine ⟨(a, ⟨b.1 - 1, by omega⟩), Finset.mem_univ _, ?_⟩
    ext <;> simp; omega

private lemma finrank_le_card_of_span_finset {F M : Type*} [Field F] [AddCommGroup M]
    [Module F M] (s : Finset M)
    (hspan : Submodule.span F (s : Set M) = ⊤) :
    Module.finrank F M ≤ s.card := by
  have h := finrank_span_le_card (R := F) (s : Set M)
  rw [hspan, finrank_top] at h
  simpa using h

private lemma basis_sum_coe {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {S : Submodule F V} {ι : Type*} [Fintype ι] (b : Module.Basis ι F S)
    {x : V} (hx : x ∈ S) :
    x = ∑ i : ι, b.repr ⟨x, hx⟩ i • (b i : V) := by
  classical
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
    congrArg Subtype.val (b.sum_repr ⟨x, hx⟩).symm

private lemma f_mem_W_zero_of_odd {F : Type u} [Field F] (A : SSKEObj F) {x y : A.V}
    (hx : x ∈ A.𝒱 1) (hy : y ∈ A.𝒱 1) : A.f x y ∈ A.𝒲 0 :=
  (show (1 : ZMod 2) + 1 = 0 by decide) ▸ f_mem_grading A hx hy

private lemma f_mem_span_of_basis {F : Type u} [Field F] (A : SSKEObj F)
    {d₁ d₂ d : ZMod 2} {m n : ℕ} (b₁ : Module.Basis (Fin m) F (A.𝒱 d₁))
    (b₂ : Module.Basis (Fin n) F (A.𝒱 d₂)) (S : Submodule F (A.𝒲 d))
    (hmem : ∀ (x y : A.V), x ∈ A.𝒱 d₁ → y ∈ A.𝒱 d₂ → A.f x y ∈ A.𝒲 d)
    (hbasis : ∀ (i : Fin m) (j : Fin n),
      (⟨A.f (b₁ i : A.V) (b₂ j : A.V), hmem _ _ (b₁ i).2 (b₂ j).2⟩ : A.𝒲 d) ∈ S)
    (x y : A.V) (hx : x ∈ A.𝒱 d₁) (hy : y ∈ A.𝒱 d₂) :
    (⟨A.f x y, hmem x y hx hy⟩ : A.𝒲 d) ∈ S := by
  have heq : (⟨A.f x y, hmem x y hx hy⟩ : A.𝒲 d) =
      ∑ i : Fin m, ∑ j : Fin n, (b₁.repr ⟨x, hx⟩ i * b₂.repr ⟨y, hy⟩ j) •
        (⟨A.f (b₁ i : A.V) (b₂ j : A.V), hmem _ _ (b₁ i).2 (b₂ j).2⟩ : A.𝒲 d) := by
    apply Subtype.ext; change A.f x y = _
    conv_lhs => rw [basis_sum_coe b₁ hx, basis_sum_coe b₂ hy]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, LinearMap.sum_apply,
      map_smul, LinearMap.smul_apply, mul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  rw [heq]; exact sum_mem fun i _ ↦ sum_mem fun j _ ↦ S.smul_mem _ (hbasis i j)

private lemma proj_codomain_eq_top {F : Type u} [Field F] (A : SSKEObj F) (d : ZMod 2)
    (S : Submodule F (A.𝒲 d))
    (hgen : ∀ a b : A.V, (⟨proj A.𝒲 d (A.f a b), proj_mem A.𝒲 d (A.f a b)⟩ : A.𝒲 d) ∈ S) :
    S = ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ ?_
  have hw : (z : A.W) ∈ Submodule.span F {y : A.W | ∃ a b : A.V, A.f a b = y} := by
    rw [A.span_range]; trivial
  rw [← (Subtype.ext (proj_of_mem_same A.𝒲 z.2) :
    (⟨proj A.𝒲 d (z : A.W), proj_mem A.𝒲 d (z : A.W)⟩ : A.𝒲 d) = z)]
  refine Submodule.span_induction
    (p := fun y _ ↦ (⟨proj A.𝒲 d y, proj_mem A.𝒲 d y⟩ : A.𝒲 d) ∈ S)
    ?_ (by
      have h0 : (⟨proj A.𝒲 d (0 : A.W), proj_mem A.𝒲 d (0 : A.W)⟩ : A.𝒲 d) = 0 :=
        Subtype.ext (map_zero _)
      rw [h0]; exact zero_mem S)
    (fun y₁ y₂ _ _ h1 h2 ↦ by
      have ha : (⟨proj A.𝒲 d (y₁ + y₂), proj_mem A.𝒲 d (y₁ + y₂)⟩ : A.𝒲 d) =
          ⟨proj A.𝒲 d y₁, proj_mem A.𝒲 d y₁⟩ + ⟨proj A.𝒲 d y₂, proj_mem A.𝒲 d y₂⟩ :=
        Subtype.ext (map_add _ _ _)
      rw [ha]; exact add_mem h1 h2)
    (fun c y _ h1 ↦ by
      have hs : (⟨proj A.𝒲 d (c • y), proj_mem A.𝒲 d (c • y)⟩ : A.𝒲 d) =
          c • ⟨proj A.𝒲 d y, proj_mem A.𝒲 d y⟩ := Subtype.ext (map_smul _ _ _)
      rw [hs]; exact S.smul_mem c h1) hw
  rintro _ ⟨a, b, rfl⟩; exact hgen a b

private lemma span_even_codomain_eq_top {F : Type u} [Field F] [NeZero (2 : F)] (A : SSKEObj F)
    {m n : ℕ} (b₀ : Module.Basis (Fin m) F (A.𝒱 0)) (b₁ : Module.Basis (Fin n) F (A.𝒱 1)) :
    Submodule.span F
      ({z : A.𝒲 0 | ∃ (i r : Fin m), i < r ∧ (z : A.W) = A.f (b₀ i : A.V) (b₀ r : A.V)} ∪
       {z : A.𝒲 0 | ∃ (j s : Fin n), j ≤ s ∧ (z : A.W) = A.f (b₁ j : A.V) (b₁ s : A.V)}) = ⊤ := by
  set S₀ : Submodule F (A.𝒲 0) :=
    Submodule.span F
      ({z : A.𝒲 0 | ∃ (i r : Fin m), i < r ∧ (z : A.W) = A.f (b₀ i : A.V) (b₀ r : A.V)} ∪
       {z : A.𝒲 0 | ∃ (j s : Fin n), j ≤ s ∧ (z : A.W) = A.f (b₁ j : A.V) (b₁ s : A.V)})
  have hmem00 : ∀ (x y : A.V), x ∈ A.𝒱 0 → y ∈ A.𝒱 0 → A.f x y ∈ A.𝒲 0 := fun x y hx hy ↦ by
    simpa using f_mem_grading A hx hy
  have h00 := f_mem_span_of_basis A b₀ b₀ S₀ hmem00 fun i r ↦ by
    rcases lt_trichotomy i r with hir | rfl | hri
    · exact Submodule.subset_span (Or.inl ⟨i, r, hir, rfl⟩)
    · have hsub : (⟨A.f (b₀ i : A.V) (b₀ i : A.V), hmem00 _ _ (b₀ i).2 (b₀ i).2⟩ : A.𝒲 0) = 0 :=
        Subtype.ext (self_eq_zero_of_skew_even (F := F) (f_skew A (b₀ i).2 (b₀ i).2))
      rw [hsub]; exact zero_mem S₀
    · have hskew : A.f (b₀ i : A.V) (b₀ r : A.V) = -(A.f (b₀ r : A.V) (b₀ i : A.V)) := by
        simpa using f_skew A (b₀ i).2 (b₀ r).2
      have hsub : (⟨A.f (b₀ i : A.V) (b₀ r : A.V), hmem00 _ _ (b₀ i).2 (b₀ r).2⟩ : A.𝒲 0) =
          -(⟨A.f (b₀ r : A.V) (b₀ i : A.V), hmem00 _ _ (b₀ r).2 (b₀ i).2⟩ : A.𝒲 0) :=
        Subtype.ext hskew
      rw [hsub]; exact S₀.neg_mem (Submodule.subset_span (Or.inl ⟨r, i, hri, rfl⟩))
  have h11 := f_mem_span_of_basis A b₁ b₁ S₀ (fun x y hx hy ↦ f_mem_W_zero_of_odd A hx hy)
      fun j s ↦ by
    rcases le_or_gt j s with hjs | hsj
    · exact Submodule.subset_span (Or.inr ⟨j, s, hjs, rfl⟩)
    · have hsymm : A.f (b₁ j : A.V) (b₁ s : A.V) = A.f (b₁ s : A.V) (b₁ j : A.V) := by
        simpa using f_skew A (b₁ j).2 (b₁ s).2
      have hsub : (⟨A.f (b₁ j : A.V) (b₁ s : A.V),
            f_mem_W_zero_of_odd A (b₁ j).2 (b₁ s).2⟩ : A.𝒲 0) =
          (⟨A.f (b₁ s : A.V) (b₁ j : A.V),
            f_mem_W_zero_of_odd A (b₁ s).2 (b₁ j).2⟩ : A.𝒲 0) := Subtype.ext hsymm
      rw [hsub]; exact Submodule.subset_span (Or.inr ⟨s, j, le_of_lt hsj, rfl⟩)
  refine proj_codomain_eq_top A 0 S₀ fun a b ↦ ?_
  have hsplit : A.f a b =
      A.f (proj A.𝒱 0 a) (proj A.𝒱 0 b) + A.f (proj A.𝒱 0 a) (proj A.𝒱 1 b) +
      A.f (proj A.𝒱 1 a) (proj A.𝒱 0 b) + A.f (proj A.𝒱 1 a) (proj A.𝒱 1 b) := by
    conv_lhs => rw [← proj_zero_add_proj_one A.𝒱 a, ← proj_zero_add_proj_one A.𝒱 b]
    simp only [map_add, LinearMap.add_apply]; ac_rfl
  have hp01 : proj A.𝒲 0 (A.f (proj A.𝒱 0 a) (proj A.𝒱 1 b)) = 0 :=
    proj_of_mem_ne A.𝒲 (f_mem_grading A (proj_mem A.𝒱 0 a) (proj_mem A.𝒱 1 b)) (by decide)
  have hp10 : proj A.𝒲 0 (A.f (proj A.𝒱 1 a) (proj A.𝒱 0 b)) = 0 :=
    proj_of_mem_ne A.𝒲 (f_mem_grading A (proj_mem A.𝒱 1 a) (proj_mem A.𝒱 0 b)) (by decide)
  have hmem00' : A.f (proj A.𝒱 0 a) (proj A.𝒱 0 b) ∈ A.𝒲 0 :=
    hmem00 _ _ (proj_mem A.𝒱 0 a) (proj_mem A.𝒱 0 b)
  have hmem11' : A.f (proj A.𝒱 1 a) (proj A.𝒱 1 b) ∈ A.𝒲 0 :=
    f_mem_W_zero_of_odd A (proj_mem A.𝒱 1 a) (proj_mem A.𝒱 1 b)
  have hp_eq : (⟨proj A.𝒲 0 (A.f a b), proj_mem A.𝒲 0 (A.f a b)⟩ : A.𝒲 0) =
      ⟨A.f (proj A.𝒱 0 a) (proj A.𝒱 0 b), hmem00'⟩ +
      ⟨A.f (proj A.𝒱 1 a) (proj A.𝒱 1 b), hmem11'⟩ := by
    apply Subtype.ext; rw [hsplit]
    simp only [map_add, hp01, hp10, add_zero, Submodule.coe_add]
    rw [proj_of_mem_same A.𝒲 hmem00', proj_of_mem_same A.𝒲 hmem11']
  rw [hp_eq]
  exact add_mem (h00 _ _ (proj_mem A.𝒱 0 a) (proj_mem A.𝒱 0 b))
    (h11 _ _ (proj_mem A.𝒱 1 a) (proj_mem A.𝒱 1 b))

private lemma span_odd_codomain_eq_top {F : Type u} [Field F] (A : SSKEObj F)
    {m n : ℕ} (b₀ : Module.Basis (Fin m) F (A.𝒱 0)) (b₁ : Module.Basis (Fin n) F (A.𝒱 1)) :
    Submodule.span F
      {z : A.𝒲 1 | ∃ (i : Fin m) (j : Fin n), (z : A.W) = A.f (b₀ i : A.V) (b₁ j : A.V)} = ⊤ := by
  set S₁ : Submodule F (A.𝒲 1) :=
    Submodule.span F
      {z : A.𝒲 1 | ∃ (i : Fin m) (j : Fin n), (z : A.W) = A.f (b₀ i : A.V) (b₁ j : A.V)}
  have hmem01 : ∀ (x y : A.V), x ∈ A.𝒱 0 → y ∈ A.𝒱 1 → A.f x y ∈ A.𝒲 1 := fun x y hx hy ↦ by
    simpa using f_mem_grading A hx hy
  have h01 := f_mem_span_of_basis A b₀ b₁ S₁ hmem01 fun i j ↦ Submodule.subset_span ⟨i, j, rfl⟩
  have h10 : ∀ {x y : A.V} (hx : x ∈ A.𝒱 1) (hy : y ∈ A.𝒱 0),
      (⟨A.f x y, by simpa using f_mem_grading A hx hy⟩ : A.𝒲 1) ∈ S₁ := by
    intro x y hx hy
    have hskew : A.f x y = -(A.f y x) := by simpa using f_skew A hx hy
    have hsub : (⟨A.f x y, by simpa using f_mem_grading A hx hy⟩ : A.𝒲 1) =
        -(⟨A.f y x, hmem01 y x hy hx⟩ : A.𝒲 1) := Subtype.ext hskew
    rw [hsub]; exact S₁.neg_mem (h01 y x hy hx)
  refine proj_codomain_eq_top A 1 S₁ fun a b ↦ ?_
  have hsplit : A.f a b =
      A.f (proj A.𝒱 0 a) (proj A.𝒱 0 b) + A.f (proj A.𝒱 0 a) (proj A.𝒱 1 b) +
      A.f (proj A.𝒱 1 a) (proj A.𝒱 0 b) + A.f (proj A.𝒱 1 a) (proj A.𝒱 1 b) := by
    conv_lhs => rw [← proj_zero_add_proj_one A.𝒱 a, ← proj_zero_add_proj_one A.𝒱 b]
    simp only [map_add, LinearMap.add_apply]; ac_rfl
  have hp00 : proj A.𝒲 1 (A.f (proj A.𝒱 0 a) (proj A.𝒱 0 b)) = 0 :=
    proj_of_mem_ne A.𝒲 (f_mem_grading A (proj_mem A.𝒱 0 a) (proj_mem A.𝒱 0 b)) (by decide)
  have hp11 : proj A.𝒲 1 (A.f (proj A.𝒱 1 a) (proj A.𝒱 1 b)) = 0 :=
    proj_of_mem_ne A.𝒲 (f_mem_grading A (proj_mem A.𝒱 1 a) (proj_mem A.𝒱 1 b)) (by decide)
  have hmem01' : A.f (proj A.𝒱 0 a) (proj A.𝒱 1 b) ∈ A.𝒲 1 :=
    hmem01 _ _ (proj_mem A.𝒱 0 a) (proj_mem A.𝒱 1 b)
  have hmem10' : A.f (proj A.𝒱 1 a) (proj A.𝒱 0 b) ∈ A.𝒲 1 := by
    simpa using f_mem_grading A (proj_mem A.𝒱 1 a) (proj_mem A.𝒱 0 b)
  have hp_eq : (⟨proj A.𝒲 1 (A.f a b), proj_mem A.𝒲 1 (A.f a b)⟩ : A.𝒲 1) =
      ⟨A.f (proj A.𝒱 0 a) (proj A.𝒱 1 b), hmem01'⟩ +
      ⟨A.f (proj A.𝒱 1 a) (proj A.𝒱 0 b), hmem10'⟩ := by
    apply Subtype.ext; rw [hsplit]
    simp only [map_add, hp00, hp11, zero_add, add_zero, Submodule.coe_add]
    rw [proj_of_mem_same A.𝒲 hmem01', proj_of_mem_same A.𝒲 hmem10']
  rw [hp_eq]
  exact add_mem (h01 _ _ (proj_mem A.𝒱 0 a) (proj_mem A.𝒱 1 b))
    (h10 (proj_mem A.𝒱 1 a) (proj_mem A.𝒱 0 b))

private lemma exists_basis_zero_eq {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] {m : ℕ} (hk : Module.finrank F M = m + 1) {v : M} (hv : v ≠ 0) :
    ∃ b : Module.Basis (Fin (m + 1)) F M, b 0 = v := by
  classical
  have hli : LinearIndepOn F id ({v} : Set M) := LinearIndepOn.singleton hv
  let b_ext := Module.Basis.extend hli
  have hcard : Fintype.card (hli.extend (Set.subset_univ ({v} : Set M))) = m + 1 := by
    rw [← Module.finrank_eq_card_basis b_ext, hk]
  let e : Fin (m + 1) ≃ hli.extend (Set.subset_univ ({v} : Set M)) :=
    Fintype.equivOfCardEq ((Fintype.card_fin (m + 1)).trans hcard.symm)
  let idx0 : hli.extend (Set.subset_univ ({v} : Set M)) :=
    ⟨v, hli.subset_extend (Set.subset_univ ({v} : Set M)) (Set.mem_singleton v)⟩
  let b : Module.Basis (Fin (m + 1)) F M := b_ext.reindex (e.trans (Equiv.swap (e 0) idx0)).symm
  refine ⟨b, ?_⟩
  simp only [b, Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.trans_apply]
  rw [Equiv.swap_apply_left]
  exact Module.Basis.extend_apply_self hli idx0

private lemma finrank_W_zero_le_of_rad_even {F : Type u} [Field F] [NeZero (2 : F)]
    (A : SSKEObj F) {m n : ℕ} (hm : Module.finrank F (A.𝒱 0) = m + 1)
    (hn : Module.finrank F (A.𝒱 1) = n) {v₀ : A.V} (hv₀ : v₀ ∈ A.𝒱 0) (hv₀_ne : v₀ ≠ 0)
    (hrad : ∀ u : A.V, A.f v₀ u = 0) :
    Module.finrank F (A.𝒲 0) ≤ Nat.choose m 2 + Nat.choose (n + 1) 2 := by
  classical
  obtain ⟨b₀, hb₀⟩ :=
    exists_basis_zero_eq hm (fun (h : (⟨v₀, hv₀⟩ : A.𝒱 0) = 0) ↦ hv₀_ne (congrArg Subtype.val h))
  let b₁ : Module.Basis (Fin n) F (A.𝒱 1) := (Module.finBasis F (A.𝒱 1)).reindex (finCongr hn)
  have hb₀_zero : (b₀ 0 : A.V) = v₀ := congrArg Subtype.val hb₀
  let F_even := Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦
    (0 : Fin (m + 1)) < p.1 ∧ p.1 < p.2
  let F_odd := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≤ p.2
  let g_even : Fin (m + 1) × Fin (m + 1) → A.𝒲 0 := fun p ↦
    ⟨A.f (b₀ p.1 : A.V) (b₀ p.2 : A.V), by simpa using f_mem_grading A (b₀ p.1).2 (b₀ p.2).2⟩
  let g_odd : Fin n × Fin n → A.𝒲 0 := fun p ↦
    ⟨A.f (b₁ p.1 : A.V) (b₁ p.2 : A.V), f_mem_W_zero_of_odd A (b₁ p.1).2 (b₁ p.2).2⟩
  have hspan : Submodule.span F ((F_even.image g_even ∪ F_odd.image g_odd : Finset (A.𝒲 0)) :
      Set (A.𝒲 0)) = ⊤ := by
    rw [Finset.coe_union, Finset.coe_image, Finset.coe_image, ← span_even_codomain_eq_top A b₀ b₁]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact Or.inl ⟨p.1, p.2, (Finset.mem_filter.mp hp).2.2, rfl⟩
      · exact Or.inr ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, rfl⟩
    · rintro z (⟨i, r, hir, hzeq⟩ | ⟨j, s, hjs, hzeq⟩)
      · rcases eq_or_ne i 0 with rfl | hi0
        · rw [(Subtype.ext (by simp [hzeq, hb₀_zero, hrad]) : z = 0)]; exact zero_mem _
        · rw [← (Subtype.ext hzeq.symm : g_even (i, r) = z)]
          exact Submodule.subset_span (Or.inl ⟨(i, r),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.pos_of_ne_zero hi0, hir⟩, rfl⟩)
      · rw [← (Subtype.ext hzeq.symm : g_odd (j, s) = z)]
        exact Submodule.subset_span
          (Or.inr ⟨(j, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs⟩, rfl⟩)
  calc Module.finrank F (A.𝒲 0)
      ≤ (F_even.image g_even ∪ F_odd.image g_odd).card := finrank_le_card_of_span_finset _ hspan
    _ ≤ (F_even.image g_even).card + (F_odd.image g_odd).card := Finset.card_union_le _ _
    _ ≤ F_even.card + F_odd.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = Nat.choose m 2 + Nat.choose (n + 1) 2 := by rw [card_fin_pos_lt m, card_fin_le n]

private lemma finrank_W_one_le_of_rad_even {F : Type u} [Field F]
    (A : SSKEObj F) {m n : ℕ} (hm : Module.finrank F (A.𝒱 0) = m + 1)
    (hn : Module.finrank F (A.𝒱 1) = n) {v₀ : A.V} (hv₀ : v₀ ∈ A.𝒱 0) (hv₀_ne : v₀ ≠ 0)
    (hrad : ∀ u : A.V, A.f v₀ u = 0) :
    Module.finrank F (A.𝒲 1) ≤ m * n := by
  classical
  obtain ⟨b₀, hb₀⟩ :=
    exists_basis_zero_eq hm (fun (h : (⟨v₀, hv₀⟩ : A.𝒱 0) = 0) ↦ hv₀_ne (congrArg Subtype.val h))
  let b₁ : Module.Basis (Fin n) F (A.𝒱 1) := (Module.finBasis F (A.𝒱 1)).reindex (finCongr hn)
  have hb₀_zero : (b₀ 0 : A.V) = v₀ := congrArg Subtype.val hb₀
  let F_mix := Finset.univ.filter fun p : Fin (m + 1) × Fin n ↦ (0 : Fin (m + 1)) < p.1
  let g_mix : Fin (m + 1) × Fin n → A.𝒲 1 := fun p ↦
    ⟨A.f (b₀ p.1 : A.V) (b₁ p.2 : A.V), by simpa using f_mem_grading A (b₀ p.1).2 (b₁ p.2).2⟩
  have hspan : Submodule.span F ((F_mix.image g_mix : Finset (A.𝒲 1)) : Set (A.𝒲 1)) = ⊤ := by
    rw [Finset.coe_image, ← span_odd_codomain_eq_top A b₀ b₁]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨p, _, rfl⟩; exact ⟨p.1, p.2, rfl⟩
    · rintro z ⟨i, j, hzeq⟩
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [(Subtype.ext (by simp [hzeq, hb₀_zero, hrad]) : z = 0)]; exact zero_mem _
      · rw [← (Subtype.ext hzeq.symm : g_mix (i, j) = z)]
        exact Submodule.subset_span
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.pos_of_ne_zero hi0⟩, rfl⟩
  exact (finrank_le_card_of_span_finset _ hspan).trans
    (Finset.card_image_le.trans (le_of_eq (card_fin_pos_fst m n)))

private lemma finrank_W_zero_le_of_rad_odd {F : Type u} [Field F] [NeZero (2 : F)]
    (A : SSKEObj F) {m n : ℕ} (hm : Module.finrank F (A.𝒱 0) = m)
    (hn : Module.finrank F (A.𝒱 1) = n + 1) {v₁ : A.V} (hv₁ : v₁ ∈ A.𝒱 1) (hv₁_ne : v₁ ≠ 0)
    (hrad : ∀ u : A.V, A.f v₁ u = 0) :
    Module.finrank F (A.𝒲 0) ≤ Nat.choose m 2 + Nat.choose (n + 1) 2 := by
  classical
  let b₀ : Module.Basis (Fin m) F (A.𝒱 0) := (Module.finBasis F (A.𝒱 0)).reindex (finCongr hm)
  obtain ⟨b₁, hb₁⟩ :=
    exists_basis_zero_eq hn (fun (h : (⟨v₁, hv₁⟩ : A.𝒱 1) = 0) ↦ hv₁_ne (congrArg Subtype.val h))
  have hb₁_zero : (b₁ 0 : A.V) = v₁ := congrArg Subtype.val hb₁
  let F_even := Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2
  let F_odd := Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦
    (0 : Fin (n + 1)) < p.1 ∧ p.1 ≤ p.2
  let g_even : Fin m × Fin m → A.𝒲 0 := fun p ↦
    ⟨A.f (b₀ p.1 : A.V) (b₀ p.2 : A.V), by simpa using f_mem_grading A (b₀ p.1).2 (b₀ p.2).2⟩
  let g_odd : Fin (n + 1) × Fin (n + 1) → A.𝒲 0 := fun p ↦
    ⟨A.f (b₁ p.1 : A.V) (b₁ p.2 : A.V), f_mem_W_zero_of_odd A (b₁ p.1).2 (b₁ p.2).2⟩
  have hspan : Submodule.span F ((F_even.image g_even ∪ F_odd.image g_odd : Finset (A.𝒲 0)) :
      Set (A.𝒲 0)) = ⊤ := by
    rw [Finset.coe_union, Finset.coe_image, Finset.coe_image, ← span_even_codomain_eq_top A b₀ b₁]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact Or.inl ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, rfl⟩
      · exact Or.inr ⟨p.1, p.2, (Finset.mem_filter.mp hp).2.2, rfl⟩
    · rintro z (⟨i, r, hir, hzeq⟩ | ⟨j, s, hjs, hzeq⟩)
      · rw [← (Subtype.ext hzeq.symm : g_even (i, r) = z)]
        exact Submodule.subset_span
          (Or.inl ⟨(i, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩, rfl⟩)
      · rcases eq_or_ne j 0 with rfl | hj0
        · rw [(Subtype.ext (by simp [hzeq, hb₁_zero, hrad]) : z = 0)]; exact zero_mem _
        · rw [← (Subtype.ext hzeq.symm : g_odd (j, s) = z)]
          exact Submodule.subset_span (Or.inr ⟨(j, s),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.pos_of_ne_zero hj0, hjs⟩, rfl⟩)
  calc Module.finrank F (A.𝒲 0)
      ≤ (F_even.image g_even ∪ F_odd.image g_odd).card := finrank_le_card_of_span_finset _ hspan
    _ ≤ (F_even.image g_even).card + (F_odd.image g_odd).card := Finset.card_union_le _ _
    _ ≤ F_even.card + F_odd.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = Nat.choose m 2 + Nat.choose (n + 1) 2 := by rw [card_fin_lt m, card_fin_pos_le n]

private lemma finrank_W_one_le_of_rad_odd {F : Type u} [Field F]
    (A : SSKEObj F) {m n : ℕ} (hm : Module.finrank F (A.𝒱 0) = m)
    (hn : Module.finrank F (A.𝒱 1) = n + 1) {v₁ : A.V} (hv₁ : v₁ ∈ A.𝒱 1) (hv₁_ne : v₁ ≠ 0)
    (hrad : ∀ u : A.V, A.f v₁ u = 0) :
    Module.finrank F (A.𝒲 1) ≤ m * n := by
  classical
  let b₀ : Module.Basis (Fin m) F (A.𝒱 0) := (Module.finBasis F (A.𝒱 0)).reindex (finCongr hm)
  obtain ⟨b₁, hb₁⟩ :=
    exists_basis_zero_eq hn (fun (h : (⟨v₁, hv₁⟩ : A.𝒱 1) = 0) ↦ hv₁_ne (congrArg Subtype.val h))
  have hb₁_zero : (b₁ 0 : A.V) = v₁ := congrArg Subtype.val hb₁
  let F_mix := Finset.univ.filter fun p : Fin m × Fin (n + 1) ↦ (0 : Fin (n + 1)) < p.2
  let g_mix : Fin m × Fin (n + 1) → A.𝒲 1 := fun p ↦
    ⟨A.f (b₀ p.1 : A.V) (b₁ p.2 : A.V), by simpa using f_mem_grading A (b₀ p.1).2 (b₁ p.2).2⟩
  have hspan : Submodule.span F ((F_mix.image g_mix : Finset (A.𝒲 1)) : Set (A.𝒲 1)) = ⊤ := by
    rw [Finset.coe_image, ← span_odd_codomain_eq_top A b₀ b₁]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨p, _, rfl⟩; exact ⟨p.1, p.2, rfl⟩
    · rintro z ⟨i, j, hzeq⟩
      rcases eq_or_ne j 0 with rfl | hj0
      · have hskew : A.f (b₀ i : A.V) v₁ = -(A.f v₁ (b₀ i : A.V)) := by
          simpa using f_skew A (b₀ i).2 hv₁
        rw [(Subtype.ext (by simp [hzeq, hb₁_zero, hskew, hrad]) : z = 0)]; exact zero_mem _
      · rw [← (Subtype.ext hzeq.symm : g_mix (i, j) = z)]
        exact Submodule.subset_span
          ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.pos_of_ne_zero hj0⟩, rfl⟩
  exact (finrank_le_card_of_span_finset _ hspan).trans
    (Finset.card_image_le.trans (le_of_eq (card_fin_pos_snd m n)))

private lemma split_rad_of_forall_f_eq_zero {F : Type u} [Field F] (A : SSKEObj F)
    {v : A.V} (hrad : ∀ u : A.V, A.f v u = 0) :
    (∀ u : A.V, A.f (proj A.𝒱 0 v) u = 0) ∧ (∀ u : A.V, A.f (proj A.𝒱 1 v) u = 0) := by
  have hhom : ∀ (j : ZMod 2) (w : A.V), w ∈ A.𝒱 j →
      A.f (proj A.𝒱 0 v) w = 0 ∧ A.f (proj A.𝒱 1 v) w = 0 := by
    intro j w hw
    have hsum : A.f (proj A.𝒱 0 v) w + A.f (proj A.𝒱 1 v) w = 0 := by
      rw [← LinearMap.add_apply, ← map_add, proj_zero_add_proj_one, hrad w]
    have hp := congrArg (proj A.𝒲 (0 + j)) hsum
    rw [map_add, map_zero,
      proj_of_mem_same A.𝒲 (f_mem_grading A (proj_mem A.𝒱 0 v) hw),
      proj_of_mem_ne A.𝒲 (f_mem_grading A (proj_mem A.𝒱 1 v) hw)
        (by rcases eq_zero_or_eq_one j with rfl | rfl <;> decide), add_zero] at hp
    exact ⟨hp, by rwa [hp, zero_add] at hsum⟩
  refine ⟨fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [← proj_zero_add_proj_one A.𝒱 u, map_add,
      (hhom 0 (proj A.𝒱 0 u) (proj_mem A.𝒱 0 u)).1,
      (hhom 1 (proj A.𝒱 1 u) (proj_mem A.𝒱 1 u)).1, add_zero]
  · rw [← proj_zero_add_proj_one A.𝒱 u, map_add,
      (hhom 0 (proj A.𝒱 0 u) (proj_mem A.𝒱 0 u)).2,
      (hhom 1 (proj A.𝒱 1 u) (proj_mem A.𝒱 1 u)).2, add_zero]

private lemma finrank_W_pos_of_nontrivial {F : Type u} [Field F] (A : SSKEObj F) :
    0 < Module.finrank F (A.𝒲 0) + Module.finrank F (A.𝒲 1) := by
  rw [Submodule.finrank_add_eq_of_isCompl (Superalgebra.isCompl A.𝒲)]
  exact Module.finrank_pos

private lemma proj_one_eq_zero_of_rad_odd {F : Type u} [Field F] [NeZero (2 : F)]
    (A : SSKEObj F) {m n : ℕ} (hm : Module.finrank F (A.𝒱 0) = m)
    (hn : Module.finrank F (A.𝒱 1) = n)
    (hw0 : Module.finrank F (A.𝒲 0) = Nat.choose m 2 + Nat.choose (n + 1) 2)
    {v : A.V} (hrad1 : ∀ u : A.V, A.f (proj A.𝒱 1 v) u = 0) :
    proj A.𝒱 1 v = 0 := by
  by_contra hv1_ne
  have hn_pos : 0 < n := by
    rw [← hn]; exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨proj A.𝒱 1 v, proj_mem A.𝒱 1 v⟩, fun h ↦ hv1_ne (congrArg Subtype.val h)⟩
  obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
  rw [Nat.succ_eq_add_one] at hk_eq; rw [hk_eq] at hn hw0
  have hle0 := finrank_W_zero_le_of_rad_odd A hm hn (proj_mem A.𝒱 1 v) hv1_ne hrad1
  rw [hw0] at hle0
  have hch : Nat.choose (k + 1 + 1) 2 = Nat.choose (k + 1) 2 + (k + 1) := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  omega

/-- An `SSKEObj F` has non-degenerate bilinear map iff `ofSSKEObj A` is a generalized
Heisenberg Lie superalgebra. -/
theorem isGeneralizedHeisenberg_ofSSKEObj_of_nonDegenerate {F : Type u} [Field F]
    (A : SSKEObj F) (hnd : IsNonDegenerateBilinear A.f) :
    LieSuperalgebra.IsGeneralizedHeisenberg (ofSSKEObj A).grading := by
  rw [LieSuperalgebra.isGeneralizedHeisenberg_iff]
  refine ⟨inferInstance, le_antisymm ?_ ?_⟩
  · intro p hp
    have hrad : ∀ u : A.V, A.f (ofSSKECarrierEquiv A p).1 u = 0 := by
      intro u
      have hbr0 : bracket (ofSSKEObj A).grading p ((ofSSKECarrierEquiv A).symm (u, 0)) = 0 :=
        (mem_centerSubmodule_iff (ofSSKEObj A).grading).mp hp _
      have hbr1 := ofSSKEObj_bracket A p ((ofSSKECarrierEquiv A).symm (u, 0))
      rw [hbr0, LinearEquiv.apply_symm_apply] at hbr1
      have hzero := congrArg (fun x ↦ (ofSSKECarrierEquiv A x).2) hbr1
      rw [LinearEquiv.apply_symm_apply] at hzero; exact hzero.symm
    have hv0 : (ofSSKECarrierEquiv A p).1 = 0 :=
      (A.skewSuperSymmetric.isNonDegenerateBilinear_iff_left A.gradingPreserving).mp hnd _ hrad
    have hw : (ofSSKECarrierEquiv A p).2 ∈
        Submodule.span F {y : A.W | ∃ a b : A.V, A.f a b = y} := by rw [A.span_range]; trivial
    rw [show p = (ofSSKECarrierEquiv A).symm (0, (ofSSKECarrierEquiv A p).2) from
      (ofSSKECarrierEquiv A).injective
        (by rw [LinearEquiv.apply_symm_apply]; exact Prod.ext hv0 rfl)]
    refine Submodule.span_induction
      (p := fun z _ ↦ ((ofSSKECarrierEquiv A).symm ((0 : A.V), z)) ∈
        derivedSubmodule (ofSSKEObj A).grading)
      ?_ (by
        have h0 : (ofSSKECarrierEquiv A).symm (0 : A.V × A.W) = 0 := map_zero _
        exact (show ((0 : A.V), (0 : A.W)) = (0 : A.V × A.W) from rfl) ▸ h0 ▸ zero_mem _)
      (fun z₁ z₂ _ _ ha hb ↦ by
        have heq : (ofSSKECarrierEquiv A).symm ((0 : A.V), z₁ + z₂) =
            (ofSSKECarrierEquiv A).symm (0, z₁) + (ofSSKECarrierEquiv A).symm (0, z₂) := by
          rw [← map_add]
          exact congrArg (ofSSKECarrierEquiv A).symm (Prod.ext (add_zero 0).symm rfl)
        rw [heq]; exact add_mem ha hb)
      (fun c z _ ha ↦ by
        have heq : (ofSSKECarrierEquiv A).symm ((0 : A.V), c • z) =
            c • (ofSSKECarrierEquiv A).symm (0, z) := by
          rw [← map_smul]
          exact congrArg (ofSSKECarrierEquiv A).symm (Prod.ext (smul_zero c).symm rfl)
        rw [heq]; exact Submodule.smul_mem _ c ha) hw
    rintro _ ⟨a, b, rfl⟩
    have hbr := ofSSKEObj_bracket A
      ((ofSSKECarrierEquiv A).symm (a, 0)) ((ofSSKECarrierEquiv A).symm (b, 0))
    simp only [LinearEquiv.apply_symm_apply] at hbr
    rw [← hbr]; exact bracket_mem_derivedSubmodule (ofSSKEObj A).grading _ _
  · exact ((LieSuperalgebra.isNilpotentOfClassTwo_iff (ofSSKEObj A).grading).mp
      (ofSSKEObj A).isNilpotentOfClassTwo).2

private def directProdGradingEquiv {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (𝒱 : ZMod 2 → Submodule F V) (𝒲 : ZMod 2 → Submodule F W)
    (i : ZMod 2) : ↥(LieSuperalgebra.directProdGrading 𝒱 𝒲 i) ≃ₗ[F] ↥(𝒱 i) × ↥(𝒲 i) where
  toFun p := ⟨⟨p.1.1, (mem_directProdGrading_iff.mp p.2).1⟩,
    ⟨p.1.2, (mem_directProdGrading_iff.mp p.2).2⟩⟩
  invFun q := ⟨(q.1.1, q.2.1), mem_directProdGrading_iff.mpr ⟨q.1.2, q.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finrank_ofSSKEObj_grading_zero {F : Type u} [Field F] (A : SSKEObj F)
    {m n : ℕ} (hm : Module.finrank F (A.𝒱 0) = m)
    (hw0 : Module.finrank F (A.𝒲 0) = Nat.choose m 2 + Nat.choose (n + 1) 2) :
    Module.finrank F ((ofSSKEObj A).grading 0) = Nat.choose (m + 1) 2 + Nat.choose (n + 1) 2 := by
  change Module.finrank F ↥(LieSuperalgebra.directProdGrading A.𝒱 A.𝒲 0) = _
  rw [(directProdGradingEquiv A.𝒱 A.𝒲 0).finrank_eq, Module.finrank_prod, hm, hw0]
  have hch : Nat.choose (m + 1) 2 = Nat.choose m 2 + m := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  omega

private lemma finrank_ofSSKEObj_grading_one {F : Type u} [Field F] (A : SSKEObj F)
    {m n : ℕ} (hn : Module.finrank F (A.𝒱 1) = n) (hw1 : Module.finrank F (A.𝒲 1) = m * n) :
    Module.finrank F ((ofSSKEObj A).grading 1) = m * n + n := by
  change Module.finrank F ↥(LieSuperalgebra.directProdGrading A.𝒱 A.𝒲 1) = _
  rw [(directProdGradingEquiv A.𝒱 A.𝒲 1).finrank_eq, Module.finrank_prod, hn, hw1]
  omega

/-- **Maximal-Rank Theorem** (Theorem `\label{theo49}`, lines 808–810): if `A : SSKEObj F` has
dimension `(m | n)` and maximal rank `(Nat.choose m 2 + Nat.choose (n + 1) 2 | m * n)` over a
field of characteristic not `2`, then `L_f = ofSSKEObj A` is a generalized Heisenberg Lie
superalgebra of superdimension `(Nat.choose (m + 1) 2 + Nat.choose (n + 1) 2 | m * n + n)`. -/
theorem isGeneralizedHeisenberg_ofSSKEObj_of_maxRank {F : Type u} [Field F] [NeZero (2 : F)]
    (A : SSKEObj F) {m n : ℕ} (hm : Module.finrank F (A.𝒱 0) = m)
    (hn : Module.finrank F (A.𝒱 1) = n)
    (hw0 : Module.finrank F (A.𝒲 0) = Nat.choose m 2 + Nat.choose (n + 1) 2)
    (hw1 : Module.finrank F (A.𝒲 1) = m * n) :
    LieSuperalgebra.IsGeneralizedHeisenberg (ofSSKEObj A).grading ∧
      Module.finrank F ((ofSSKEObj A).grading 0) = Nat.choose (m + 1) 2 + Nat.choose (n + 1) 2 ∧
      Module.finrank F ((ofSSKEObj A).grading 1) = m * n + n := by
  refine ⟨isGeneralizedHeisenberg_ofSSKEObj_of_nonDegenerate A ?_,
    finrank_ofSSKEObj_grading_zero A hm hw0, finrank_ofSSKEObj_grading_one A hn hw1⟩
  rw [A.skewSuperSymmetric.isNonDegenerateBilinear_iff_left A.gradingPreserving]
  intro v hrad
  obtain ⟨hrad0, hrad1⟩ := split_rad_of_forall_f_eq_zero A hrad
  have hv0 : proj A.𝒱 0 v = 0 := by
    by_contra hv0_ne
    have hm_pos : 0 < m := by
      rw [← hm]; exact Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨proj A.𝒱 0 v, proj_mem A.𝒱 0 v⟩, fun h ↦ hv0_ne (congrArg Subtype.val h)⟩
    obtain ⟨m', hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
    rw [Nat.succ_eq_add_one] at hm_eq; rw [hm_eq] at hm hw0 hw1
    have hle0 := finrank_W_zero_le_of_rad_even A hm hn (proj_mem A.𝒱 0 v) hv0_ne hrad0
    have hle1 := finrank_W_one_le_of_rad_even A hm hn (proj_mem A.𝒱 0 v) hv0_ne hrad0
    have hw_pos := finrank_W_pos_of_nontrivial A
    rw [hw0] at hle0 hw_pos; rw [hw1] at hle1 hw_pos
    cases m' with
    | zero =>
      simp only [zero_add, one_mul, zero_mul] at hw_pos hle1
      have hn0 : n = 0 := by omega
      subst hn0
      have h02 : Nat.choose 0 2 = 0 := by decide
      have h12 : Nat.choose (0 + 1) 2 = 0 := by decide
      rw [h02] at hle0
      rw [h12, zero_add] at hw_pos hle0
      omega
    | succ k =>
      have hch : Nat.choose (k + 1 + 1) 2 = Nat.choose (k + 1) 2 + (k + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      omega
  have hv1 : proj A.𝒱 1 v = 0 := proj_one_eq_zero_of_rad_odd A hm hn hw0 hrad1
  rw [← proj_zero_add_proj_one A.𝒱 v, hv0, hv1, add_zero]

/-- **Even Maximal-Rank Corollary** (Corollary, lines 838–840): if `A : SSKEObj F` is even of
dimension `(m | n)` (`m ≠ 1`) and rank `(Nat.choose m 2 + Nat.choose (n + 1) 2 | 0)` over a field
of characteristic not `2`, then `L_f = ofSSKEObj A` is a generalized Heisenberg Lie superalgebra
of superdimension `(Nat.choose (m + 1) 2 + Nat.choose (n + 1) 2 | n)`. -/
theorem isGeneralizedHeisenberg_ofSSKEObj_of_isEvenSSKE {F : Type u} [Field F] [NeZero (2 : F)]
    (A : SSKEObj F) {m n : ℕ} (heven : IsEvenSSKE A) (hm_ne : m ≠ 1)
    (hm : Module.finrank F (A.𝒱 0) = m) (hn : Module.finrank F (A.𝒱 1) = n)
    (hw0 : Module.finrank F (A.𝒲 0) = Nat.choose m 2 + Nat.choose (n + 1) 2) :
    LieSuperalgebra.IsGeneralizedHeisenberg (ofSSKEObj A).grading ∧
      Module.finrank F ((ofSSKEObj A).grading 0) = Nat.choose (m + 1) 2 + Nat.choose (n + 1) 2 ∧
      Module.finrank F ((ofSSKEObj A).grading 1) = n := by
  have hw1 : Module.finrank F (A.𝒲 1) = 0 := finrank_W_one_eq_zero_of_isEvenSSKE heven
  refine ⟨isGeneralizedHeisenberg_ofSSKEObj_of_nonDegenerate A ?_,
    finrank_ofSSKEObj_grading_zero A hm hw0, ?_⟩
  · rw [A.skewSuperSymmetric.isNonDegenerateBilinear_iff_left A.gradingPreserving]
    intro v hrad
    obtain ⟨hrad0, hrad1⟩ := split_rad_of_forall_f_eq_zero A hrad
    have hv0 : proj A.𝒱 0 v = 0 := by
      by_contra hv0_ne
      have hm_pos : 0 < m := by
        rw [← hm]; exact Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨proj A.𝒱 0 v, proj_mem A.𝒱 0 v⟩, fun h ↦ hv0_ne (congrArg Subtype.val h)⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
      have hm' : Module.finrank F (A.𝒱 0) = (k + 1) + 1 := by omega
      have hle0 := finrank_W_zero_le_of_rad_even A hm' hn (proj_mem A.𝒱 0 v) hv0_ne hrad0
      rw [hw0, show 2 + k = k + 2 by omega] at hle0
      have hch : Nat.choose (k + 2) 2 = Nat.choose (k + 1) 2 + (k + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      omega
    have hv1 : proj A.𝒱 1 v = 0 := proj_one_eq_zero_of_rad_odd A hm hn hw0 hrad1
    rw [← proj_zero_add_proj_one A.𝒱 v, hv0, hv1, add_zero]
  · change Module.finrank F ↥(LieSuperalgebra.directProdGrading A.𝒱 A.𝒲 1) = n
    rw [(directProdGradingEquiv A.𝒱 A.𝒲 1).finrank_eq, Module.finrank_prod, hn, hw1, add_zero]

/-- **Odd Maximal-Rank Corollary** (Corollary, lines 852–854): if `A : SSKEObj F` is odd of
dimension `(m | n)` and rank `(0 | m * n)`, then `L_f = ofSSKEObj A` is a generalized Heisenberg
Lie superalgebra of superdimension `(m | m * n + n)`. -/
theorem isGeneralizedHeisenberg_ofSSKEObj_of_isOddSSKE {F : Type u} [Field F]
    (A : SSKEObj F) {m n : ℕ} (hodd : IsOddSSKE A)
    (hm : Module.finrank F (A.𝒱 0) = m) (hn : Module.finrank F (A.𝒱 1) = n)
    (hw1 : Module.finrank F (A.𝒲 1) = m * n) :
    LieSuperalgebra.IsGeneralizedHeisenberg (ofSSKEObj A).grading ∧
      Module.finrank F ((ofSSKEObj A).grading 0) = m ∧
      Module.finrank F ((ofSSKEObj A).grading 1) = m * n + n := by
  have hw0 : Module.finrank F (A.𝒲 0) = 0 := finrank_W_zero_eq_zero_of_isOddSSKE hodd
  refine ⟨isGeneralizedHeisenberg_ofSSKEObj_of_nonDegenerate A ?_, ?_,
    finrank_ofSSKEObj_grading_one A hn hw1⟩
  · rw [A.skewSuperSymmetric.isNonDegenerateBilinear_iff_left A.gradingPreserving]
    intro v hrad
    obtain ⟨hrad0, hrad1⟩ := split_rad_of_forall_f_eq_zero A hrad
    have hw_pos := finrank_W_pos_of_nontrivial A
    rw [hw0, hw1, zero_add] at hw_pos
    have hm_pos : 0 < m := Nat.pos_of_mul_pos_right hw_pos
    have hn_pos : 0 < n := Nat.pos_of_mul_pos_left hw_pos
    have hv0 : proj A.𝒱 0 v = 0 := by
      by_contra hv0_ne
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
      rw [Nat.succ_eq_add_one] at hk_eq; rw [hk_eq] at hm hw1
      have hle1 := finrank_W_one_le_of_rad_even A hm hn (proj_mem A.𝒱 0 v) hv0_ne hrad0
      rw [hw1, Nat.succ_mul] at hle1; omega
    have hv1 : proj A.𝒱 1 v = 0 := by
      by_contra hv1_ne
      obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
      rw [Nat.succ_eq_add_one] at hk_eq; rw [hk_eq] at hn hw1
      have hle1 := finrank_W_one_le_of_rad_odd A hm hn (proj_mem A.𝒱 1 v) hv1_ne hrad1
      rw [hw1, Nat.mul_succ] at hle1; omega
    rw [← proj_zero_add_proj_one A.𝒱 v, hv0, hv1, add_zero]
  · change Module.finrank F ↥(LieSuperalgebra.directProdGrading A.𝒱 A.𝒲 0) = m
    rw [(directProdGradingEquiv A.𝒱 A.𝒲 0).finrank_eq, Module.finrank_prod, hm, hw0, add_zero]

/-- **Counterexample to unamended Even Maximal-Rank Corollary (`main.tex:838–840`) at
`m = 1, n = 1`**:
Over any field `F`, the even object `A : SSKEObj F` with `V = F × F` (`dim V = (1 | 1)`),
`W = F × (Fin 0 → F)` (`dim W = (1 | 0) = (choose 1 2 + choose 2 2 | 0)`), and
`f ((x₀, x₁), (y₀, y₁)) = (x₁ * y₁, 0)` is even of the stated dimension and rank, yet
`ofSSKEObj A` is not generalized Heisenberg because `((1, 0), 0)` is central but not derived. -/
theorem counterexample_evenMaxRank_one_one (F : Type u) [Field F] :
    ∃ A : SSKEObj F,
      IsEvenSSKE A ∧
      Module.finrank F (A.𝒱 0) = 1 ∧
      Module.finrank F (A.𝒱 1) = 1 ∧
      Module.finrank F (A.𝒲 0) = Nat.choose 1 2 + Nat.choose (1 + 1) 2 ∧
      Module.finrank F (A.𝒲 1) = 0 ∧
      ¬ LieSuperalgebra.IsGeneralizedHeisenberg (ofSSKEObj A).grading := by
  let f₀ : (F × F) →ₗ[F] (F × F) →ₗ[F] (F × (Fin 0 → F)) :=
    LinearMap.mk₂ F (fun x y ↦ (x.2 * y.2, 0))
      (fun x₁ x₂ y ↦ Prod.ext (add_mul _ _ _) (by simp))
      (fun c x y ↦ Prod.ext (smul_mul_assoc _ _ _) (by simp))
      (fun x y₁ y₂ ↦ Prod.ext (mul_add _ _ _) (by simp))
      (fun c x y ↦ Prod.ext (mul_smul_comm _ _ _) (by simp))
  let A : SSKEObj F :=
    { V := F × F
      addCommGroupV := inferInstance
      moduleV := inferInstance
      finiteDimensionalV := inferInstance
      nontrivialV := ⟨⟨(1, 0), (0, 0), by simp⟩⟩
      𝒱 := prodGrading F F F
      decompositionV := instDecompositionProdGrading F F F
      W := F × (Fin 0 → F)
      addCommGroupW := inferInstance
      moduleW := inferInstance
      finiteDimensionalW := inferInstance
      nontrivialW := ⟨⟨(1, 0), (0, 0), by simp⟩⟩
      𝒲 := prodGrading F F (Fin 0 → F)
      decompositionW := instDecompositionProdGrading F F (Fin 0 → F)
      f := f₀
      gradingPreserving := isGradingPreservingBilinear_iff.mpr fun i j x y hx hy ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · rw [mem_prodGrading_zero_iff] at hx
          rw [zero_add, mem_prodGrading_zero_iff]; simp [f₀, hx]
        · rw [mem_prodGrading_zero_iff] at hx
          rw [zero_add, mem_prodGrading_one_iff]
          simp [f₀, hx]
        · rw [mem_prodGrading_zero_iff] at hy
          rw [add_zero, mem_prodGrading_one_iff]
          simp [f₀, hy]
        · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_prodGrading_zero_iff]; rfl
      skewSuperSymmetric := isSkewSuperSymmetricBilinear_iff.mpr fun i j x y hx hy ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
        · rw [mem_prodGrading_zero_iff] at hx hy; simp [f₀, hx, hy]
        · rw [mem_prodGrading_zero_iff] at hx; simp [f₀, hx]
        · rw [mem_prodGrading_zero_iff] at hy; simp [f₀, hy]
        · rw [koszulSign_one_one, Units.neg_smul, one_smul, neg_neg]
          exact Prod.ext (mul_comm _ _) rfl
      span_range := eq_top_iff.mpr fun w _ ↦ by
        have hw : f₀ (0, w.1) (0, 1) = w :=
          Prod.ext (mul_one w.1) (Subsingleton.elim _ _)
        rw [← hw]
        exact Submodule.subset_span ⟨(0, w.1), (0, 1), rfl⟩ }
  refine ⟨A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isEvenSSKE_iff]
    refine ⟨fun x hx y _ ↦ ?_, fun x _ y hy ↦ ?_⟩
    · rw [mem_prodGrading_zero_iff] at hx; simp [A, f₀, hx]
    · rw [mem_prodGrading_zero_iff] at hy; simp [A, f₀, hy]
  · have e0 : F ≃ₗ[F] ↥(A.𝒱 0) :=
      { toFun := fun a ↦ ⟨(a, 0), (mem_prodGrading_zero_iff F _ _).mpr rfl⟩
        invFun := fun x ↦ x.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦
          Subtype.ext (Prod.ext rfl ((mem_prodGrading_zero_iff F _ _).mp x.2).symm)
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
        map_smul' := fun c _ ↦ Subtype.ext (Prod.ext rfl (smul_zero c).symm) }
    rw [← e0.finrank_eq, Module.finrank_self]
  · have e1 : F ≃ₗ[F] ↥(A.𝒱 1) :=
      { toFun := fun a ↦ ⟨(0, a), (mem_prodGrading_one_iff F _ _).mpr rfl⟩
        invFun := fun x ↦ x.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦
          Subtype.ext (Prod.ext ((mem_prodGrading_one_iff F _ _).mp x.2).symm rfl)
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero 0).symm rfl)
        map_smul' := fun c _ ↦ Subtype.ext (Prod.ext (smul_zero c).symm rfl) }
    rw [← e1.finrank_eq, Module.finrank_self]
  · have ew0 : F ≃ₗ[F] ↥(A.𝒲 0) :=
      { toFun := fun a ↦ ⟨(a, 0), (mem_prodGrading_zero_iff F _ _).mpr rfl⟩
        invFun := fun x ↦ x.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦
          Subtype.ext (Prod.ext rfl ((mem_prodGrading_zero_iff F _ _).mp x.2).symm)
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
        map_smul' := fun c _ ↦ Subtype.ext (Prod.ext rfl (smul_zero c).symm) }
    rw [← ew0.finrank_eq, Module.finrank_self]; decide
  · have hbot : A.𝒲 1 = ⊥ := eq_bot_iff.mpr fun w hw ↦
      Prod.ext ((mem_prodGrading_one_iff F _ _).mp hw) (Subsingleton.elim _ _)
    rw [hbot, finrank_bot]
  · intro hHeis
    rw [LieSuperalgebra.isGeneralizedHeisenberg_iff] at hHeis
    let z₀ : (ofSSKEObj A).carrier := (ofSSKECarrierEquiv A).symm ((1, 0), (0, 0))
    have hz₀Z : z₀ ∈ centerSubmodule (ofSSKEObj A).grading :=
      (mem_centerSubmodule_iff _).mpr fun p ↦ (ofSSKECarrierEquiv A).injective <| by
        rw [ofSSKEObj_bracket, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_zero]
        exact Prod.ext rfl (Prod.ext (by simp [A, f₀]) rfl)
    have hD_le : derivedSubmodule (ofSSKEObj A).grading ≤
        LinearMap.ker (LinearMap.fst F A.V A.W ∘ₗ (ofSSKECarrierEquiv A).toLinearMap) := by
      rw [derivedSubmodule_le_iff]
      intro p q
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
        ofSSKEObj_bracket, LinearEquiv.apply_symm_apply, LinearMap.fst_apply]
    have hz₀D : z₀ ∈ derivedSubmodule (ofSSKEObj A).grading := hHeis.2 ▸ hz₀Z
    have h10 : ((1 : F), (0 : F)) = 0 := hD_le hz₀D
    exact one_ne_zero (congrArg Prod.fst h10)

end MaximalRank

end Papers.arxiv_2303_15088
