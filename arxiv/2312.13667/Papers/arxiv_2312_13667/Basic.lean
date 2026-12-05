module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Calogero-like model
   without rearrangement symmetry", arXiv:2312.13667 (v1), https://arxiv.org/abs/2312.13667,
   DOI: https://doi.org/10.3390/sym16010027. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Basic Definitions for the Asymmetric Calogero-like Model

Core definitions, Weyl chamber geometry on `ℝ^A`, coupling reparametrizations, and
Weyl-chamber-dependent differential operators for M. Znojil, *Calogero-like model without
rearrangement symmetry* (`arXiv:2312.13667v1`, Sections 1–4).

## Main Definitions

* `Papers.arxiv_2312_13667.calogeroCoupling` and `angularParam`: the centrifugal-type coupling
  parametrization `C = ℓ(ℓ + 1)` and its principal branch `ℓ(C) = -1/2 + √(1/4 + C)` (`Eq. (5)`).
* `Papers.arxiv_2312_13667.openWeylChamber`, `closedWeylChamber`, `collisionLocus`, and
  `comFreeSubspace`: decomposition of `ℝ^A` (and its center-of-mass-free subspace `ℝ^{A-1}`)
  into `A!` open Weyl chambers `W_a = {x | x_{a(0)} < x_{a(1)} < ⋯ < x_{a(A-1)}}` separated by
  the collision hyperplanes `x_i = x_j`.
* `Papers.arxiv_2312_13667.symmetricCalogeroPotential`, `asymmetricCalogeroPotential`,
  `calogeroOperatorApply`, and `asymmetricCalogeroOperatorApply`: the conventional symmetric
  `A`-body Calogero Hamiltonian (`Eq. (1)`) and its Weyl-chamber-dependent `A!`-parametric
  generalization (`Eq. (21)`–`(22)`).
-/

public section

namespace Papers.arxiv_2312_13667

open scoped BigOperators
open MeasureTheory Set

/-! ### 1. Centrifugal Coupling and Angular-Momentum Reparametrization (`Eq. (5)`) -/

/-- Centrifugal-like coupling constant `C(ℓ) = ℓ(ℓ + 1)` (`Section 2`, `Eq. (5)`). -/
@[expose] def calogeroCoupling (ℓ : ℝ) : ℝ := ℓ * (ℓ + 1)

/-- Principal angular-momentum branch `ℓ(C) = -1/2 + √(1/4 + C)` for `C ≥ -1/4` (`Eq. (5)`). -/
@[expose] noncomputable def angularParam (C : ℝ) : ℝ := -(1 / 2 : ℝ) + Real.sqrt (1 / 4 + C)

theorem calogeroCoupling_def (ℓ : ℝ) : calogeroCoupling ℓ = ℓ * (ℓ + 1) := rfl

theorem angularParam_def (C : ℝ) :
    angularParam C = -(1 / 2 : ℝ) + Real.sqrt (1 / 4 + C) := rfl

@[simp]
theorem calogeroCoupling_neg_sub_one (ℓ : ℝ) :
    calogeroCoupling (-ℓ - 1) = calogeroCoupling ℓ := by
  simp only [calogeroCoupling]
  ring

theorem calogeroCoupling_eq_iff (ℓ₁ ℓ₂ : ℝ) :
    calogeroCoupling ℓ₁ = calogeroCoupling ℓ₂ ↔ ℓ₁ = ℓ₂ ∨ ℓ₁ + ℓ₂ = -1 := by
  simp only [calogeroCoupling]
  constructor
  · intro h
    have hfac : (ℓ₁ - ℓ₂) * (ℓ₁ + ℓ₂ + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  · rintro (rfl | h)
    · rfl
    · have h1 : ℓ₁ = -ℓ₂ - 1 := by linarith
      rw [h1]
      ring

theorem angularParam_gt_neg_half {C : ℝ} (hC : -(1 / 4 : ℝ) < C) :
    -(1 / 2 : ℝ) < angularParam C := by
  have hpos : 0 < 1 / 4 + C := by linarith
  have hsqrt : 0 < Real.sqrt (1 / 4 + C) := Real.sqrt_pos.mpr hpos
  simp only [angularParam]
  linarith

theorem calogeroCoupling_gt_neg_quarter {ℓ : ℝ} (hℓ : -(1 / 2 : ℝ) < ℓ) :
    -(1 / 4 : ℝ) < calogeroCoupling ℓ := by
  have hsq : 0 < (ℓ + 1 / 2) ^ 2 := sq_pos_of_pos (by linarith)
  simp only [calogeroCoupling]
  linarith

theorem calogeroCoupling_angularParam {C : ℝ} (hC : -(1 / 4 : ℝ) ≤ C) :
    calogeroCoupling (angularParam C) = C := by
  have hnonneg : 0 ≤ 1 / 4 + C := by linarith
  simp only [calogeroCoupling, angularParam]
  have hsq : Real.sqrt (1 / 4 + C) ^ 2 = 1 / 4 + C := Real.sq_sqrt hnonneg
  linarith [show (-(1 / 2 : ℝ) + Real.sqrt (1 / 4 + C)) *
      (-(1 / 2 : ℝ) + Real.sqrt (1 / 4 + C) + 1) =
      Real.sqrt (1 / 4 + C) ^ 2 - 1 / 4 by ring]

theorem angularParam_calogeroCoupling {ℓ : ℝ} (hℓ : -(1 / 2 : ℝ) ≤ ℓ) :
    angularParam (calogeroCoupling ℓ) = ℓ := by
  have hnonneg : 0 ≤ ℓ + 1 / 2 := by linarith
  simp only [angularParam, calogeroCoupling]
  have hid : 1 / 4 + ℓ * (ℓ + 1) = (ℓ + 1 / 2) ^ 2 := by ring
  rw [hid, Real.sqrt_sq hnonneg]
  ring

theorem angularParam_injOn : Set.InjOn angularParam (Set.Ici (-(1 / 4 : ℝ))) := by
  intro C₁ hC₁ C₂ hC₂ h_eq
  calc
    C₁ = calogeroCoupling (angularParam C₁) := (calogeroCoupling_angularParam hC₁).symm
    _ = calogeroCoupling (angularParam C₂) := by rw [h_eq]
    _ = C₂ := calogeroCoupling_angularParam hC₂

/-! ### 2. Weyl Chambers `W_a ⊂ ℝ^A` and Collision Hyperplanes -/

/-- Open Weyl chamber `W_a = {x ∈ ℝ^A | x_{a(0)} < x_{a(1)} < ⋯ < x_{a(A-1)}}` labeled by a
particle ordering `a : Equiv.Perm (Fin A)`. -/
@[expose] def openWeylChamber {A : ℕ} (a : Equiv.Perm (Fin A)) : Set (Fin A → ℝ) :=
  {x | ∀ i j : Fin A, i < j → x (a i) < x (a j)}

/-- Closed Weyl chamber `\overline{W_a}` labeled by `a : Equiv.Perm (Fin A)`. -/
@[expose] def closedWeylChamber {A : ℕ} (a : Equiv.Perm (Fin A)) : Set (Fin A → ℝ) :=
  {x | ∀ i j : Fin A, i < j → x (a i) ≤ x (a j)}

/-- Two-particle collision hyperplane `{x ∈ ℝ^A | x_i = x_j}`. -/
@[expose] def collisionHyperplane {A : ℕ} (i j : Fin A) : Set (Fin A → ℝ) :=
  {x | x i = x j}

/-- Union of all two-particle collision hyperplanes `⋃_{i < j} {x ∈ ℝ^A | x_i = x_j}`. -/
@[expose] def collisionLocus (A : ℕ) : Set (Fin A → ℝ) :=
  ⋃ (i : Fin A) (j : Fin A) (_ : i < j), collisionHyperplane i j

/-- Center-of-mass-free hyperplane `{x ∈ ℝ^A | ∑ m, x_m = 0}` representing `ℝ^{A-1}`. -/
def comFreeSubspace (A : ℕ) : Submodule ℝ (Fin A → ℝ) where
  carrier := {x | ∑ m : Fin A, x m = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hx hy ⊢
    linarith
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hx ⊢
    rw [hx, mul_zero]

/-- Reduced open Weyl chamber in the center-of-mass-free subspace `comFreeSubspace A`. -/
@[expose] def reducedWeylChamber {A : ℕ} (a : Equiv.Perm (Fin A)) : Set (comFreeSubspace A) :=
  {x | (x : Fin A → ℝ) ∈ openWeylChamber a}

@[simp]
theorem mem_openWeylChamber_iff {A : ℕ} {a : Equiv.Perm (Fin A)} {x : Fin A → ℝ} :
    x ∈ openWeylChamber a ↔ ∀ i j : Fin A, i < j → x (a i) < x (a j) :=
  Iff.rfl

@[simp]
theorem mem_closedWeylChamber_iff {A : ℕ} {a : Equiv.Perm (Fin A)} {x : Fin A → ℝ} :
    x ∈ closedWeylChamber a ↔ ∀ i j : Fin A, i < j → x (a i) ≤ x (a j) :=
  Iff.rfl

@[simp]
theorem mem_comFreeSubspace_iff {A : ℕ} {x : Fin A → ℝ} :
    x ∈ comFreeSubspace A ↔ ∑ m : Fin A, x m = 0 :=
  Iff.rfl

theorem openWeylChamber_subset_closed {A : ℕ} (a : Equiv.Perm (Fin A)) :
    openWeylChamber a ⊆ closedWeylChamber a :=
  fun _ hx i j hij => le_of_lt (hx i j hij)

theorem openWeylChamber_nonempty {A : ℕ} (a : Equiv.Perm (Fin A)) :
    (openWeylChamber a).Nonempty := by
  refine ⟨fun m => (a.symm m : ℝ), fun i j hij => ?_⟩
  simp only [Equiv.symm_apply_apply, Nat.cast_lt]
  exact hij

theorem reducedWeylChamber_nonempty {A : ℕ} (hA : 1 ≤ A) (a : Equiv.Perm (Fin A)) :
    (reducedWeylChamber a).Nonempty := by
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let x : Fin A → ℝ := fun m => (a.symm m : ℝ) - ((A : ℝ) - 1) / 2
  have hsum : ∑ m : Fin A, x m = 0 := by
    have hperm : ∑ m : Fin A, (a.symm m : ℝ) = ∑ i : Fin A, (i : ℝ) :=
      Equiv.sum_comp a.symm (fun i : Fin A => (i : ℝ))
    have hfin : ∑ i : Fin A, (i : ℝ) = (A : ℝ) * ((A : ℝ) - 1) / 2 := by
      have hnat : (∑ i ∈ Finset.range A, i) * 2 = A * (A - 1) :=
        Finset.sum_range_id_mul_two A
      have hcast : (∑ i : Fin A, (i : ℝ)) * 2 = (A : ℝ) * ((A : ℝ) - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ))]
        have h1 : (((∑ i ∈ Finset.range A, i) * 2 : ℕ) : ℝ) = ((A * (A - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hA] at h1
        push_cast at h1 ⊢
        exact h1
      linarith
    simp only [x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hperm, hfin]
    field_simp [hA0]
    ring
  refine ⟨⟨x, hsum⟩, fun i j hij => ?_⟩
  simp only [x, Equiv.symm_apply_apply]
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  linarith

theorem isOpen_openWeylChamber {A : ℕ} (a : Equiv.Perm (Fin A)) :
    IsOpen (openWeylChamber a) := by
  have heq : openWeylChamber a =
      ⋂ p : {p : Fin A × Fin A // p.1 < p.2}, {x : Fin A → ℝ | x (a p.1.1) < x (a p.1.2)} := by
    ext x
    simp only [mem_openWeylChamber_iff, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall,
      Prod.forall]
  rw [heq]
  refine isOpen_iInter_of_finite fun p => ?_
  exact isOpen_lt (continuous_apply (a p.1.1)) (continuous_apply (a p.1.2))

theorem convex_openWeylChamber {A : ℕ} (a : Equiv.Perm (Fin A)) :
    Convex ℝ (openWeylChamber a) := by
  intro x hx y hy c d hc hd hcd i j hij
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 := hx i j hij
  have h2 := hy i j hij
  rcases eq_or_lt_of_le hc with rfl | hc'
  · simp only [zero_add] at hcd
    subst hcd
    simpa using h2
  · have hmul1 : c * x (a i) < c * x (a j) := mul_lt_mul_of_pos_left h1 hc'
    have hmul2 : d * y (a i) ≤ d * y (a j) := mul_le_mul_of_nonneg_left (le_of_lt h2) hd
    linarith

theorem injective_of_mem_openWeylChamber {A : ℕ} {a : Equiv.Perm (Fin A)} {x : Fin A → ℝ}
    (hx : x ∈ openWeylChamber a) : Function.Injective x := by
  intro m n hmn
  by_contra hne
  have hsymm : a.symm m ≠ a.symm n := fun h => hne (a.symm.injective h)
  rcases lt_trichotomy (a.symm m) (a.symm n) with hlt | heq | hgt
  · have hlt' := hx (a.symm m) (a.symm n) hlt
    simp only [Equiv.apply_symm_apply] at hlt'
    linarith
  · exact hsymm heq
  · have hgt' := hx (a.symm n) (a.symm m) hgt
    simp only [Equiv.apply_symm_apply] at hgt'
    linarith

theorem disjoint_openWeylChamber {A : ℕ} {a b : Equiv.Perm (Fin A)} (hab : a ≠ b) :
    Disjoint (openWeylChamber a) (openWeylChamber b) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  let S : Finset (Fin A) := Finset.univ.filter fun i => a i ≠ b i
  have hS : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hab
    ext i
    by_contra hne
    have hne' : a i ≠ b i := fun h => hne (congrArg Fin.val h)
    have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩
    rw [hempty] at this
    exact Finset.notMem_empty i this
  let i := S.min' hS
  have hi_mem : a i ≠ b i := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hmin : ∀ k < i, a k = b k := by
    intro k hk
    by_contra hne : a k ≠ b k
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
    exact not_lt_of_ge (Finset.min'_le S k hkS) hk
  let j := b.symm (a i)
  have hbj : b j = a i := b.apply_symm_apply (a i)
  have hij_ne : i ≠ j := fun h => hi_mem (by rw [← hbj, h])
  have hij : i < j := by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact hlt
    · exact False.elim (hij_ne heq)
    · have ha_eq : a j = b j := hmin j hgt
      rw [hbj] at ha_eq
      exact False.elim (hij_ne (a.injective ha_eq).symm)
  let k := a.symm (b i)
  have hak : a k = b i := a.apply_symm_apply (b i)
  have hik_ne : i ≠ k := fun h => hi_mem (by rw [← hak, h])
  have hik : i < k := by
    rcases lt_trichotomy i k with hlt | heq | hgt
    · exact hlt
    · exact False.elim (hik_ne heq)
    · have ha_eq : a k = b k := hmin k hgt
      rw [hak] at ha_eq
      exact False.elim (hik_ne (b.injective ha_eq))
  have h1 : x (b i) < x (a i) := by
    simpa [hbj] using hxb i j hij
  have h2 : x (a i) < x (b i) := by
    simpa [hak] using hxa i k hik
  linarith

theorem mem_collisionLocus_iff_not_injective {A : ℕ} (x : Fin A → ℝ) :
    x ∈ collisionLocus A ↔ ¬ Function.Injective x := by
  simp only [collisionLocus, collisionHyperplane, Set.mem_iUnion, Set.mem_ofPred_eq,
    Function.Injective, not_forall]
  constructor
  · rintro ⟨i, j, hij, hEq⟩
    exact ⟨i, j, hEq, ne_of_lt hij⟩
  · rintro ⟨i, j, hEq, hne⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ⟨i, j, hij, hEq⟩
    · exact False.elim (hne rfl)
    · exact ⟨j, i, hji, hEq.symm⟩

theorem existsUnique_openWeylChamber_of_injective {A : ℕ} {x : Fin A → ℝ}
    (hx : Function.Injective x) :
    ∃! a : Equiv.Perm (Fin A), x ∈ openWeylChamber a := by
  let a : Equiv.Perm (Fin A) := Tuple.sort x
  have ha : x ∈ openWeylChamber a := by
    intro i j hij
    have hle : x (a i) ≤ x (a j) := Tuple.monotone_sort x (le_of_lt hij)
    refine lt_of_le_of_ne hle fun hEq => ?_
    exact ne_of_lt hij (a.injective (hx hEq))
  refine ⟨a, ha, fun b hb => ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_openWeylChamber hne) hb ha

theorem union_openWeylChamber_eq_compl_collisionLocus (A : ℕ) :
    (⋃ a : Equiv.Perm (Fin A), openWeylChamber a) = (collisionLocus A)ᶜ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_compl_iff, mem_collisionLocus_iff_not_injective, not_not]
  constructor
  · rintro ⟨a, ha⟩
    exact injective_of_mem_openWeylChamber ha
  · intro hx
    rcases existsUnique_openWeylChamber_of_injective hx with ⟨a, ha, _⟩
    exact ⟨a, ha⟩

private lemma volume_collisionHyperplane_eq_zero {A : ℕ} {i j : Fin A} (hij : i ≠ j) :
    volume (collisionHyperplane i j) = 0 := by
  let W : Submodule ℝ (Fin A → ℝ) :=
    { carrier := collisionHyperplane i j
      zero_mem' := rfl
      add_mem' := fun {x y} hx hy => by
        simp only [collisionHyperplane, Set.mem_ofPred_eq, Pi.add_apply] at hx hy ⊢
        linarith
      smul_mem' := fun c {x} hx => by
        simp only [collisionHyperplane, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hx ⊢
        rw [hx] }
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have hmem : Pi.single i (1 : ℝ) ∈ W := by rw [htop]; trivial
    simp [W, collisionHyperplane, hij] at hmem
  exact Measure.addHaar_submodule volume W hW_ne_top

theorem volume_collisionLocus_eq_zero (A : ℕ) :
    volume (collisionLocus A) = 0 := by
  simp only [collisionLocus]
  refine measure_iUnion_null fun i => measure_iUnion_null fun j => measure_iUnion_null fun hij => ?_
  exact volume_collisionHyperplane_eq_zero (ne_of_lt hij)

/-! ### 3. Symmetric and Asymmetric `A`-Body Calogero Hamiltonians (`Eq. (1)`, `Eq. (21)`) -/

/-- Pairwise harmonic confinement term `\frac{1}{8} \omega^2 (u - v)^2` (`Eq. (1)`). -/
@[expose] noncomputable def pairHarmonicTerm (ω u v : ℝ) : ℝ :=
  (1 / 8 : ℝ) * ω ^ 2 * (u - v) ^ 2

/-- Pairwise inverse-square repulsion term `\frac{2C}{(u - v)^2}` (`Eq. (1)`). -/
@[expose] noncomputable def pairInverseSqTerm (C u v : ℝ) : ℝ :=
  2 * C / (u - v) ^ 2

/-- Conventional permutation-symmetric `A`-body Calogero potential (`Eq. (1)`). -/
@[expose] noncomputable def symmetricCalogeroPotential {A : ℕ} (ω C : ℝ) (x : Fin A → ℝ) : ℝ :=
  ∑ i : Fin A, ∑ j ∈ Finset.Ioi i,
    (pairHarmonicTerm ω (x i) (x j) + pairInverseSqTerm C (x i) (x j))

/-- Weyl-chamber-dependent `A!`-parametric asymmetric Calogero potential (`Eq. (21)`–`(22)`),
assigning coupling `C a` on each open Weyl chamber `W_a`. -/
noncomputable def asymmetricCalogeroPotential {A : ℕ} (ω : ℝ) (C : Equiv.Perm (Fin A) → ℝ)
    (x : Fin A → ℝ) : ℝ :=
  ∑ a : Equiv.Perm (Fin A),
    Set.indicator (openWeylChamber a) (symmetricCalogeroPotential ω (C a)) x

/-- Coordinate Laplacian `∑_{m=1}^A ∂^2 ψ / ∂ x_m^2` on `ℝ^A`. -/
@[expose] noncomputable def coordLaplacian {A : ℕ} (ψ : (Fin A → ℝ) → ℝ) (x : Fin A → ℝ) : ℝ :=
  ∑ m : Fin A, iteratedDeriv 2 (fun t => ψ (Function.update x m t)) (x m)

/-- Conventional symmetric `A`-body Calogero differential operator `H^{(A)}(ω, C) ψ` (`Eq. (1)`). -/
@[expose] noncomputable def calogeroOperatorApply {A : ℕ} (ω C : ℝ) (ψ : (Fin A → ℝ) → ℝ)
    (x : Fin A → ℝ) : ℝ :=
  -coordLaplacian ψ x + symmetricCalogeroPotential ω C x * ψ x

/-- Weyl-chamber-dependent asymmetric `A`-body Calogero differential operator
`H^{(A)}(ω, \vec{C}) ψ` (`Eq. (21)`–`(22)`). -/
@[expose] noncomputable def asymmetricCalogeroOperatorApply {A : ℕ} (ω : ℝ)
    (C : Equiv.Perm (Fin A) → ℝ) (ψ : (Fin A → ℝ) → ℝ) (x : Fin A → ℝ) : ℝ :=
  -coordLaplacian ψ x + asymmetricCalogeroPotential ω C x * ψ x

theorem pairHarmonicTerm_def (ω u v : ℝ) :
    pairHarmonicTerm ω u v = (1 / 8 : ℝ) * ω ^ 2 * (u - v) ^ 2 := rfl

theorem pairInverseSqTerm_def (C u v : ℝ) :
    pairInverseSqTerm C u v = 2 * C / (u - v) ^ 2 := rfl

theorem symmetricCalogeroPotential_def {A : ℕ} (ω C : ℝ) (x : Fin A → ℝ) :
    symmetricCalogeroPotential ω C x =
      ∑ i : Fin A, ∑ j ∈ Finset.Ioi i,
        (pairHarmonicTerm ω (x i) (x j) + pairInverseSqTerm C (x i) (x j)) := rfl

theorem coordLaplacian_def {A : ℕ} (ψ : (Fin A → ℝ) → ℝ) (x : Fin A → ℝ) :
    coordLaplacian ψ x =
      ∑ m : Fin A, iteratedDeriv 2 (fun t => ψ (Function.update x m t)) (x m) := rfl

theorem calogeroOperatorApply_def {A : ℕ} (ω C : ℝ) (ψ : (Fin A → ℝ) → ℝ) (x : Fin A → ℝ) :
    calogeroOperatorApply ω C ψ x =
      -coordLaplacian ψ x + symmetricCalogeroPotential ω C x * ψ x := rfl

theorem asymmetricCalogeroPotential_eq_on_chamber {A : ℕ} (ω : ℝ)
    (C : Equiv.Perm (Fin A) → ℝ) {a : Equiv.Perm (Fin A)} {x : Fin A → ℝ}
    (hx : x ∈ openWeylChamber a) :
    asymmetricCalogeroPotential ω C x = symmetricCalogeroPotential ω (C a) x := by
  simp only [asymmetricCalogeroPotential]
  rw [Finset.sum_eq_single a]
  · exact Set.indicator_of_mem hx _
  · intro b _ hba
    have hdisj : x ∉ openWeylChamber b :=
      Set.disjoint_left.mp (disjoint_openWeylChamber hba.symm) hx
    exact Set.indicator_of_notMem hdisj _
  · intro ha_mem
    exact False.elim (ha_mem (Finset.mem_univ a))

theorem asymmetricCalogeroOperatorApply_eq_on_chamber {A : ℕ} (ω : ℝ)
    (C : Equiv.Perm (Fin A) → ℝ) (ψ : (Fin A → ℝ) → ℝ) {a : Equiv.Perm (Fin A)}
    {x : Fin A → ℝ} (hx : x ∈ openWeylChamber a) :
    asymmetricCalogeroOperatorApply ω C ψ x = calogeroOperatorApply ω (C a) ψ x := by
  simp only [asymmetricCalogeroOperatorApply, calogeroOperatorApply,
    asymmetricCalogeroPotential_eq_on_chamber ω C hx]

theorem asymmetricCalogeroPotential_const_eq_symmetric {A : ℕ} (ω C₀ : ℝ) {x : Fin A → ℝ}
    (hx : x ∉ collisionLocus A) :
    asymmetricCalogeroPotential ω (fun _ => C₀) x = symmetricCalogeroPotential ω C₀ x := by
  have hmem : x ∈ ⋃ a : Equiv.Perm (Fin A), openWeylChamber a := by
    rw [union_openWeylChamber_eq_compl_collisionLocus]
    exact hx
  rcases Set.mem_iUnion.mp hmem with ⟨a, ha⟩
  exact asymmetricCalogeroPotential_eq_on_chamber ω (fun _ => C₀) ha

end Papers.arxiv_2312_13667
