module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oliver Nash, "Engel's theorem in Mathlib", arXiv:2304.10424 (v1),
https://arxiv.org/abs/2304.10424v1. Original paper copyright (c) 2023 Oliver Nash, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Algebra.Lie.Nilpotent

/-!
# Lie Modules, Lower Central Series, and Nilpotent Actions

This module formalizes Sections 1–3 of Oliver Nash, *"Engel's theorem in Mathlib"*
(`arXiv:2304.10424v1`), covering associative Lie rings and 2-step nilpotency, the iterated Lie
bracket characterization of nilpotent Lie modules (Equation (1)), the existence of non-zero
elements annihilated by a nilpotent Lie module action via minimal nilpotency length (Equation (2)),
and nilpotent endomorphism actions on Lie modules.

## Main declarations

* `Papers.arxiv_2304_10424.IsAssociativeLieRing`: The property that a Lie ring has an associative
  Lie bracket, `∀ x y z : L, ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆`.
* `Papers.arxiv_2304_10424.isAssociativeLieRing_iff_lie_lie_eq_zero`: A Lie ring is associative
  if and only if every double Lie bracket `⁅y, ⁅x, z⁆⁆` vanishes.
* `Papers.arxiv_2304_10424.isAssociativeLieRing_iff_lowerCentralSeries_two_eq_bot`: A Lie algebra
  is associative as a Lie ring if and only if the second term of its lower central series vanishes.
* `Papers.arxiv_2304_10424.isNilpotent_of_isAssociativeLieRing`: Every associative Lie ring is
  nilpotent.
* `Papers.arxiv_2304_10424.iteratedLie`: The `k`-fold right-nested iterated Lie bracket
  `[x₀, [x₁, ..., [x_{k-1}, m]...]]` for a tuple `x : Fin k → L` and `m : M`.
* `Papers.arxiv_2304_10424.iteratedLie_mem_lowerCentralSeries`: Every `k`-fold iterated Lie
  bracket belongs to the `k`-th term of the lower central series.
* `Papers.arxiv_2304_10424.lowerCentralSeries_le_iff_forall_iteratedLie_mem`: The `k`-th term of
  the lower central series is contained in a Lie submodule `N` if and only if `N` contains all
  `k`-fold iterated Lie brackets.
* `Papers.arxiv_2304_10424.lowerCentralSeries_eq_bot_iff_forall_iteratedLie`: The `k`-th term of
  the lower central series vanishes if and only if all `k`-fold iterated Lie brackets vanish.
* `Papers.arxiv_2304_10424.isNilpotent_iff_exists_forall_iteratedLie_eq_zero`: Equation (1),
  characterizing nilpotent Lie modules via vanishing of all `k`-fold iterated Lie brackets for some
  `k : ℕ`.
* `Papers.arxiv_2304_10424.exists_iteratedLie_ne_zero_forall_lie_eq_zero`: Explicit minimal-`k`
  witness for Equation (2): every nontrivial nilpotent Lie module contains a nonzero iterated Lie
  bracket annihilated by all elements of `L`.
* `Papers.arxiv_2304_10424.exists_ne_zero_forall_lie_eq_zero`: Equation (2): every nontrivial
  nilpotent Lie module contains a nonzero element annihilated by every element of `L`.
* `Papers.arxiv_2304_10424.nontrivial_max_triv_of_is_nilpotent`: In a nontrivial nilpotent Lie
  module, the maximal trivial Lie submodule `LieModule.maxTrivSubmodule R L M` is nontrivial.
* `Papers.arxiv_2304_10424.ActsNilpotently`: The property that a Lie algebra `L` acts nilpotently
  on a Lie module `M`, i.e., `LieModule.toEnd R L M x` is nilpotent in `Module.End R M` for every
  `x : L`.
* `Papers.arxiv_2304_10424.iteratedLie_const_eq_toEnd_pow`: For a constant tuple
  `fun _ : Fin k ↦ x`, `iteratedLie` evaluates to `((LieModule.toEnd R L M x) ^ k) m`.
* `Papers.arxiv_2304_10424.nilpotent_endo_of_nilpotent_module`: In a nilpotent Lie module, there
  exists a uniform exponent `k : ℕ` with `(LieModule.toEnd R L M x) ^ k = 0` for all `x : L`.
* `Papers.arxiv_2304_10424.actsNilpotently_of_isNilpotent`: Every nilpotent Lie module is acted
  on nilpotently by the Lie algebra.

## Source correspondence

* Section 1 & Footnote 2 (`paper.tex:159–174`): `IsAssociativeLieRing`,
  `isAssociativeLieRing_iff_lie_lie_eq_zero`,
  `isAssociativeLieRing_iff_lowerCentralSeries_two_eq_bot`,
  `isNilpotent_of_isAssociativeLieRing`.
* Equation (1) (`\label{nilpotentModuleEqn}`, `paper.tex:280–284`): `iteratedLie`,
  `lowerCentralSeries_le_iff_forall_iteratedLie_mem`,
  `lowerCentralSeries_eq_bot_iff_forall_iteratedLie`,
  `isNilpotent_iff_exists_forall_iteratedLie_eq_zero`.
* Equation (2) (`\label{nilpotentNonzeroKilled}`, `paper.tex:286–306`):
  `exists_iteratedLie_ne_zero_forall_lie_eq_zero`, `exists_ne_zero_forall_lie_eq_zero`,
  `nontrivial_max_triv_of_is_nilpotent`.
* Section 3.2 (`paper.tex:308–350`): `ActsNilpotently`,
  `actsNilpotently_iff_forall_exists_pow_eq_zero`, `actsNilpotently_iff_forall_mem_range_toEnd`,
  `iteratedLie_const_eq_toEnd_pow`, `nilpotent_endo_of_nilpotent_module`,
  `actsNilpotently_of_isNilpotent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_10424

/-! ### Section 1: Associative Lie rings and 2-step nilpotency -/

section AssociativeLieRing

/-- A Lie ring `L` is associative if its Lie bracket satisfies `⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆` for all
`x y z : L`. -/
def IsAssociativeLieRing (L : Type*) [LieRing L] : Prop :=
  ∀ x y z : L, ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆

/-- Definitional unfolding of `IsAssociativeLieRing`. -/
theorem isAssociativeLieRing_def (L : Type*) [LieRing L] :
    IsAssociativeLieRing L = ∀ x y z : L, ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ :=
  rfl

@[simp, grind =]
theorem isAssociativeLieRing_iff {L : Type*} [LieRing L] :
    IsAssociativeLieRing L ↔ ∀ x y z : L, ⁅⁅x, y⁆, z⁆ = ⁅x, ⁅y, z⁆⁆ :=
  Iff.rfl

/-- By the Leibniz (Jacobi) identity `⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆`, a Lie ring is
associative if and only if every double bracket `⁅y, ⁅x, z⁆⁆` vanishes. -/
theorem isAssociativeLieRing_iff_lie_lie_eq_zero {L : Type*} [LieRing L] :
    IsAssociativeLieRing L ↔ ∀ x y z : L, ⁅y, ⁅x, z⁆⁆ = 0 := by
  simp

/-- A Lie algebra `L` over a commutative ring `R` is associative as a Lie ring if and only if the
second term `LieModule.lowerCentralSeries R L L 2` of its lower central series is `⊥`. -/
theorem isAssociativeLieRing_iff_lowerCentralSeries_two_eq_bot {R L : Type*}
    [CommRing R] [LieRing L] [LieAlgebra R L] :
    IsAssociativeLieRing L ↔ LieModule.lowerCentralSeries R L L 2 = ⊥ := by
  rw [isAssociativeLieRing_iff_lie_lie_eq_zero]
  change (∀ x y z : L, ⁅y, ⁅x, z⁆⁆ = 0) ↔
    LieModule.lowerCentralSeries R L L (1 + 1) = ⊥
  rw [LieModule.lowerCentralSeries_succ, ← LieModule.le_max_triv_iff_bracket_eq_bot,
    LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
    LieSubmodule.lie_le_iff]
  simp only [LieSubmodule.mem_top, true_implies, LieModule.mem_maxTrivSubmodule]
  exact ⟨fun h x z y ↦ h x y z, fun h x y z ↦ h x z y⟩

/-- Every associative Lie ring is nilpotent (of nilpotency length at most `2`). -/
theorem isNilpotent_of_isAssociativeLieRing {L : Type*} [LieRing L]
    (h : IsAssociativeLieRing L) : LieRing.IsNilpotent L :=
  ⟨⟨2, (isAssociativeLieRing_iff_lowerCentralSeries_two_eq_bot (R := ℤ)).mp h⟩⟩

end AssociativeLieRing

/-! ### Section 3.1: Iterated Lie brackets and Equation (1) -/

section IteratedLie

variable {R L M : Type*}

/-- The `k`-fold right-nested iterated Lie bracket `[x₀, [x₁, ..., [x_{k-1}, m]...]]` associated to
a tuple `x : Fin k → L` and a module element `m : M`. -/
def iteratedLie [Bracket L M] : ∀ {k : ℕ}, (Fin k → L) → M → M
  | 0, _, m => m
  | _ + 1, x, m => ⁅x 0, iteratedLie (fun i ↦ x i.succ) m⁆

/-- Structural unfolding equation for `iteratedLie`. -/
theorem iteratedLie_def [Bracket L M] {k : ℕ} (x : Fin k → L) (m : M) :
    iteratedLie x m =
      match k, x with
      | 0, _ => m
      | _ + 1, x => ⁅x 0, iteratedLie (fun i ↦ x i.succ) m⁆ := by
  cases k <;> rfl

@[simp, grind =]
theorem iteratedLie_zero [Bracket L M] (x : Fin 0 → L) (m : M) :
    iteratedLie x m = m :=
  rfl

@[simp, grind =]
theorem iteratedLie_succ [Bracket L M] {k : ℕ} (x : Fin (k + 1) → L) (m : M) :
    iteratedLie x m = ⁅x 0, iteratedLie (fun i ↦ x i.succ) m⁆ :=
  rfl

/-- The iterated Lie bracket sends `0 : M` to `0`. -/
@[simp, grind =]
theorem iteratedLie_zero_right [LieRing L] [AddCommGroup M] [LieRingModule L M]
    {k : ℕ} (x : Fin k → L) :
    iteratedLie x (0 : M) = 0 := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [ih]

/-- The iterated Lie bracket is additive in the module argument `m : M`. -/
@[simp, grind =]
theorem iteratedLie_add [LieRing L] [AddCommGroup M] [LieRingModule L M]
    {k : ℕ} (x : Fin k → L) (m₁ m₂ : M) :
    iteratedLie x (m₁ + m₂) = iteratedLie x m₁ + iteratedLie x m₂ := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [ih, lie_add]

/-- The iterated Lie bracket is `R`-linear in the module argument `m : M`. -/
@[simp, grind =]
theorem iteratedLie_smul [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    {k : ℕ} (t : R) (x : Fin k → L) (m : M) :
    iteratedLie x (t • m) = t • iteratedLie x m := by
  induction k with
  | zero => rfl
  | succ _ ih => simp [ih, lie_smul]

/-- For every `k : ℕ`, tuple `x : Fin k → L`, and `m : M`, the iterated Lie bracket
`iteratedLie x m` belongs to `LieModule.lowerCentralSeries R L M k`. -/
theorem iteratedLie_mem_lowerCentralSeries [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M]
    (k : ℕ) (x : Fin k → L) (m : M) :
    iteratedLie x m ∈ LieModule.lowerCentralSeries R L M k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedLie_succ, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (x 0)) (ih (fun i ↦ x i.succ))

/-- The `k`-th term of the lower central series is contained in a Lie submodule `N` if and only if
`N` contains all `k`-fold iterated Lie brackets `iteratedLie x m`. -/
theorem lowerCentralSeries_le_iff_forall_iteratedLie_mem [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (k : ℕ) (N : LieSubmodule R L M) :
    LieModule.lowerCentralSeries R L M k ≤ N ↔
      ∀ (x : Fin k → L) (m : M), iteratedLie x m ∈ N := by
  refine ⟨fun h x m ↦ h (iteratedLie_mem_lowerCentralSeries k x m), ?_⟩
  induction k generalizing N with
  | zero =>
    intro h m _
    exact h Fin.elim0 m
  | succ k ih =>
    intro h
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.top_lie_le_iff_le_normalizer]
    refine ih N.normalizer fun x m ↦ ?_
    rw [LieSubmodule.mem_normalizer]
    intro y
    exact h (Fin.cons y x) m

/-- The `k`-th term of the lower central series of `M` equals `⊥` if and only if all `k`-fold
iterated Lie brackets `iteratedLie x m` vanish. -/
theorem lowerCentralSeries_eq_bot_iff_forall_iteratedLie [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (k : ℕ) :
    LieModule.lowerCentralSeries R L M k = ⊥ ↔
      ∀ (x : Fin k → L) (m : M), iteratedLie x m = 0 := by
  rw [← le_bot_iff, lowerCentralSeries_le_iff_forall_iteratedLie_mem]
  simp

/-- A Lie module `M` over `L` is nilpotent if and only if there exists `k : ℕ` such that every
`k`-fold iterated Lie bracket `iteratedLie x m` vanishes. -/
theorem isNilpotent_iff_exists_forall_iteratedLie_eq_zero
    [LieRing L] [AddCommGroup M] [LieRingModule L M] :
    LieModule.IsNilpotent L M ↔
      ∃ k : ℕ, ∀ (x : Fin k → L) (m : M), iteratedLie x m = 0 := by
  rw [LieModule.isNilpotent_iff ℤ]
  exact exists_congr fun k ↦ lowerCentralSeries_eq_bot_iff_forall_iteratedLie (R := ℤ) k

end IteratedLie

/-! ### Nonzero elements annihilated in a nontrivial nilpotent Lie module (Equation (2)) -/

section NonzeroKilled

variable {R L M : Type*}

/-- In a nontrivial nilpotent Lie module `M`, choosing the minimal `k + 1` for which all
`(k + 1)`-fold iterated Lie brackets vanish yields a tuple `x : Fin k → L` and `m : M` such that
`m₀ = iteratedLie x m ≠ 0` and `⁅y, iteratedLie x m⁆ = 0` for all `y : L`. -/
theorem exists_iteratedLie_ne_zero_forall_lie_eq_zero
    [LieRing L] [AddCommGroup M] [LieRingModule L M]
    [Nontrivial M] [LieModule.IsNilpotent L M] :
    ∃ (k : ℕ) (x : Fin k → L) (m : M),
      iteratedLie x m ≠ 0 ∧ ∀ y : L, ⁅y, iteratedLie x m⁆ = 0 := by
  classical
  have hex : ∃ n : ℕ, ∀ (x : Fin n → L) (m : M), iteratedLie x m = 0 :=
    isNilpotent_iff_exists_forall_iteratedLie_eq_zero.mp ‹_›
  have hn : ∀ (x : Fin (Nat.find hex) → L) (m : M), iteratedLie x m = 0 := Nat.find_spec hex
  rcases hn_eq : Nat.find hex with _ | k
  · rw [hn_eq] at hn
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    exact False.elim (hm (by simpa using hn Fin.elim0 m))
  · have hlt : ¬ ∀ (x : Fin k → L) (m : M), iteratedLie x m = 0 :=
      Nat.find_min hex (hn_eq.symm ▸ Nat.lt_succ_self k)
    push Not at hlt
    obtain ⟨x, m, hxm⟩ := hlt
    refine ⟨k, x, m, hxm, fun y ↦ ?_⟩
    rw [hn_eq] at hn
    exact hn (Fin.cons y x) m

/-- If `M` is a nontrivial nilpotent Lie module over `L`, then there exists a nonzero element
`m₀ : M` such that `⁅x, m₀⁆ = 0` for all `x : L`. -/
theorem exists_ne_zero_forall_lie_eq_zero [LieRing L] [AddCommGroup M] [LieRingModule L M]
    [Nontrivial M] [LieModule.IsNilpotent L M] :
    ∃ m₀ : M, m₀ ≠ 0 ∧ ∀ x : L, ⁅x, m₀⁆ = 0 := by
  obtain ⟨_, x, m, hne, hkill⟩ :=
    exists_iteratedLie_ne_zero_forall_lie_eq_zero (L := L) (M := M)
  exact ⟨iteratedLie x m, hne, hkill⟩

/-- In a nontrivial nilpotent Lie module `M`, the maximal trivial Lie submodule
`LieModule.maxTrivSubmodule R L M` is nontrivial. -/
theorem nontrivial_max_triv_of_is_nilpotent [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [Nontrivial M] [LieModule.IsNilpotent L M] :
    Nontrivial (LieModule.maxTrivSubmodule R L M) := by
  obtain ⟨m₀, hm₀, hkill⟩ := exists_ne_zero_forall_lie_eq_zero (L := L) (M := M)
  have hmem : m₀ ∈ LieModule.maxTrivSubmodule R L M :=
    (LieModule.mem_maxTrivSubmodule R L M m₀).mpr hkill
  refine ⟨⟨⟨m₀, hmem⟩, 0, ?_⟩⟩
  intro h
  exact hm₀ (congrArg Subtype.val h)

end NonzeroKilled

/-! ### Section 3.2: Acting nilpotently -/

section ActingNilpotently

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A Lie algebra `L` acts nilpotently on a Lie module `M` over `R` if for every `x : L`, the
induced linear endomorphism `LieModule.toEnd R L M x : Module.End R M` is nilpotent. -/
def ActsNilpotently (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] : Prop :=
  ∀ x : L, _root_.IsNilpotent (LieModule.toEnd R L M x)

/-- Definitional unfolding of `ActsNilpotently`. -/
theorem actsNilpotently_def (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M] :
    ActsNilpotently R L M = ∀ x : L, _root_.IsNilpotent (LieModule.toEnd R L M x) :=
  rfl

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

@[simp, grind =]
theorem actsNilpotently_iff :
    ActsNilpotently R L M ↔ ∀ x : L, _root_.IsNilpotent (LieModule.toEnd R L M x) :=
  Iff.rfl

/-- `L` acts nilpotently on `M` if and only if for every `x : L` there exists `k : ℕ` such that
`(LieModule.toEnd R L M x) ^ k = 0`. -/
theorem actsNilpotently_iff_forall_exists_pow_eq_zero :
    ActsNilpotently R L M ↔ ∀ x : L, ∃ k : ℕ, (LieModule.toEnd R L M x) ^ k = 0 :=
  Iff.rfl

/-- `L` acts nilpotently on `M` if and only if the image `(LieModule.toEnd R L M).range` of the
natural action map `L →ₗ⁅R⁆ Module.End R M` contains only nilpotent endomorphisms. -/
theorem actsNilpotently_iff_forall_mem_range_toEnd :
    ActsNilpotently R L M ↔
      ∀ f ∈ (LieModule.toEnd R L M).range, _root_.IsNilpotent (f : Module.End R M) := by
  simp [ActsNilpotently, LieHom.mem_range]

/-- Evaluating `iteratedLie` on the constant sequence `fun _ : Fin k ↦ x` yields the `k`-th power
of the endomorphism `LieModule.toEnd R L M x` applied to `m`. -/
theorem iteratedLie_const_eq_toEnd_pow (k : ℕ) (x : L) (m : M) :
    iteratedLie (fun _ : Fin k ↦ x) m = ((LieModule.toEnd R L M x) ^ k) m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedLie_succ, ih, pow_succ', mul_apply_eq_comp, LieModule.toEnd_apply_apply]

/-- If `M` is a nilpotent Lie module over `L`, then there exists a uniform exponent `k : ℕ` such
that `(LieModule.toEnd R L M x) ^ k = 0` for all `x : L`. -/
theorem nilpotent_endo_of_nilpotent_module [LieModule.IsNilpotent L M] :
    ∃ k : ℕ, ∀ x : L, (LieModule.toEnd R L M x) ^ k = 0 := by
  obtain ⟨k, hk⟩ := isNilpotent_iff_exists_forall_iteratedLie_eq_zero.mp ‹_›
  refine ⟨k, fun x ↦ LinearMap.ext fun m ↦ ?_⟩
  rw [LinearMap.zero_apply, ← iteratedLie_const_eq_toEnd_pow, hk]

/-- If `M` is a nilpotent Lie module over `L`, then `L` acts nilpotently on `M`. -/
theorem actsNilpotently_of_isNilpotent [LieModule.IsNilpotent L M] :
    ActsNilpotently R L M := by
  obtain ⟨k, hk⟩ := nilpotent_endo_of_nilpotent_module (R := R) (L := L) (M := M)
  exact fun x ↦ ⟨k, hk x⟩

end ActingNilpotently

end Papers.arxiv_2304_10424
