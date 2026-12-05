module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oliver Nash, "Engel's theorem in Mathlib", arXiv:2304.10424 (v1),
https://arxiv.org/abs/2304.10424v1. Original paper copyright (c) 2023 Oliver Nash, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Algebra.Lie.Weights.Cartan
public import Papers.arxiv_2304_10424.Engel
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan
import Mathlib.Tactic.FinCases

/-!
# The Zero Root Space, Cartan Subalgebras, and Canonical Benchmarks

This module formalizes Section 5 ("The zero root space", `paper.tex:529–576`) of Oliver Nash,
*"Engel's theorem in Mathlib"* (`arXiv:2304.10424v1`), together with intended-domain non-vacuity
benchmarks on the canonical `TauCeti` Lie algebras `TauCeti.heisenberg R` and
`LieAlgebra.SpecialLinear.sl (Fin 2) ℤ` with its proper diagonal Cartan subalgebra
`TauCeti.slTwoDiagonalCartan ℤ`.

Given a nilpotent Lie subalgebra `H` of a Lie algebra `L` over a commutative ring `R`, the zero
root space `L⁰ = LieAlgebra.rootSpace H (0 : H → R)` forms a Lie subalgebra
`LieAlgebra.zeroRootSubalgebra R L H` containing `H`. When `L` is Noetherian as an `R`-module,
Engel's theorem implies that `L⁰` is a nilpotent `H`-module, yielding Equation (4),
`LieAlgebra.zeroRootSubalgebra R L H = H ↔ H.IsCartanSubalgebra`, over arbitrary commutative rings
without dimension induction.

## Main declarations

* `Papers.arxiv_2304_10424.mem_rootSpace_zero_iff`: Pointwise membership characterization of the
  zero root space `LieAlgebra.rootSpace H (0 : H → R)`.
* `Papers.arxiv_2304_10424.mem_zero_root_subalgebra_iff`: Pointwise membership characterization
  of `LieAlgebra.zeroRootSubalgebra R L H`.
* `Papers.arxiv_2304_10424.isNilpotent_toEnd_genWeightSpace_zero`: A nilpotent Lie algebra acts
  nilpotently on the zero generalized weight space of a Noetherian Lie module.
* `Papers.arxiv_2304_10424.is_nilpotent_zero_weight_space`: By Engel's theorem, the zero
  generalized weight space `LieModule.genWeightSpace M (0 : L → R)` of a Noetherian Lie module `M`
  over a nilpotent Lie algebra `L` is a nilpotent Lie module.
* `Papers.arxiv_2304_10424.is_nilpotent_strict_zero_weight_space`: The strict zero weight space
  `LieModule.weightSpace M (0 : L → R)` is a nilpotent Lie module.
* `Papers.arxiv_2304_10424.isNilpotent_rootSpace_zero`: When `L` is Noetherian, the zero root
  space `L⁰` is nilpotent as an `H`-module.
* `Papers.arxiv_2304_10424.mem_rootSpace_zero_iff_exists_forall`,
  `Papers.arxiv_2304_10424.mem_zero_root_subalgebra_iff_exists_forall`: Uniform-exponent
  membership characterizations `x ∈ L⁰ ↔ ∃ k, ∀ y ∈ H, ad_y^k(x) = 0` when `L` is Noetherian.
* `Papers.arxiv_2304_10424.le_zero_root_subalgebra`: Inclusion `H ≤ zeroRootSubalgebra R L H`.
* `Papers.arxiv_2304_10424.normalizer_zero_root_subalgebra`: The zero root subalgebra `L⁰` is
  self-normalizing.
* `Papers.arxiv_2304_10424.is_cartan_of_zero_root_subalgebra_eq`: If `L⁰ = H`, then `H` is a
  Cartan subalgebra.
* `Papers.arxiv_2304_10424.zero_root_subalgebra_eq_of_is_cartan`: If `L` is Noetherian and `H` is
  a Cartan subalgebra, then `L⁰ = H`.
* `Papers.arxiv_2304_10424.zero_root_subalgebra_eq_iff_is_cartan`,
  `eq_zero_root_subalgebra_iff_is_cartan`: Equation (4): `L⁰ = H ↔ H.IsCartanSubalgebra` for
  Noetherian `L`.
* `Papers.arxiv_2304_10424.heisenberg_isAssociativeLieRing`,
  `Papers.arxiv_2304_10424.heisenberg_int_isNoetherian`,
  `Papers.arxiv_2304_10424.heisenberg_int_actsNilpotently`,
  `Papers.arxiv_2304_10424.heisenberg_rat_exists_killed_vec`: Intended-domain benchmarks on
  `TauCeti.heisenberg`.
* `Papers.arxiv_2304_10424.slTwo_int_isNoetherian`,
  `Papers.arxiv_2304_10424.slTwo_int_not_isNilpotent`,
  `Papers.arxiv_2304_10424.slTwoDiagonalCartan_int_ne_bot`,
  `Papers.arxiv_2304_10424.slTwoDiagonalCartan_int_ne_top`,
  `Papers.arxiv_2304_10424.slTwoDiagonalCartan_int_isCartan`,
  `Papers.arxiv_2304_10424.slTwoDiagonalCartan_int_zeroRootSubalgebra_eq`: Non-vacuity witness
  for Equation (4) on the non-nilpotent Noetherian Lie algebra `sl (Fin 2) ℤ` with proper
  nontrivial Cartan subalgebra `TauCeti.slTwoDiagonalCartan ℤ`.

## Source correspondence

* Section 5 (`\label{rootSpaceSect}`, `paper.tex:529–576`).
* In Lean 3 Mathlib (`paper.tex:569–571`), `weight_space` denoted the generalized weight space
  (named `LieModule.genWeightSpace` in Lean 4 Mathlib), and its nilpotency instance assumed
  `[IsNoetherian R L] [IsNoetherian R M]`, whereas `[IsNoetherian R M]` alone suffices via
  `isNilpotent_iff_forall_of_isNoetherian_module`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_10424

section GeneralTheory

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-! ### 1. Zero weight space nilpotency via Engel's theorem (`paper.tex:564–572`) -/

section ZeroWeightSpaceNilpotent

/-- Every element of a nilpotent Lie algebra `L` acts nilpotently on the zero generalized weight
space `LieModule.genWeightSpace M (0 : L → R)` of a Noetherian Lie module `M`. -/
theorem isNilpotent_toEnd_genWeightSpace_zero [LieRing.IsNilpotent L] [IsNoetherian R M]
    (x : L) :
    _root_.IsNilpotent (LieModule.toEnd R L (LieModule.genWeightSpace M (0 : L → R)) x) := by
  let N := LieModule.genWeightSpace M (0 : L → R)
  obtain ⟨k, hk⟩ := LieModule.exists_genWeightSpace_zero_le_ker_of_isNoetherian R M x
  refine ⟨k, LinearMap.ext fun ⟨m, hm⟩ ↦ Subtype.ext ?_⟩
  let f : Module.End R N := LieModule.toEnd R L N x
  let g : Module.End R M := LieModule.toEnd R L M x
  have hfg : g.comp (N : Submodule R M).subtype = (N : Submodule R M).subtype.comp f := rfl
  have happ := DFunLike.congr_fun (Module.End.commute_pow_left_of_commute hfg k) ⟨m, hm⟩
  simpa [g, f, LinearMap.mem_ker.mp (hk hm)] using happ.symm

/-- By Engel's theorem, the zero generalized weight space `LieModule.genWeightSpace M (0 : L → R)`
of a Noetherian Lie module `M` over a nilpotent Lie algebra `L` is a nilpotent Lie module. -/
theorem is_nilpotent_zero_weight_space [LieRing.IsNilpotent L] [IsNoetherian R M] :
    LieModule.IsNilpotent L (LieModule.genWeightSpace M (0 : L → R)) :=
  (isNilpotent_iff_forall_of_isNoetherian_module (R := R)).mpr
    (isNilpotent_toEnd_genWeightSpace_zero (R := R) (L := L) (M := M))

/-- The strict zero weight space `LieModule.weightSpace M (0 : L → R)` (consisting of elements
annihilated by every `x : L`) is a nilpotent Lie module over `L`. -/
theorem is_nilpotent_strict_zero_weight_space :
    LieModule.IsNilpotent L (LieModule.weightSpace M (0 : L → R)) := by
  refine (isNilpotent_iff_exists_forall_iteratedLie_eq_zero).mpr ⟨1, fun x m ↦ Subtype.ext ?_⟩
  have hm := (LieModule.mem_weightSpace (0 : L → R) m.1).mp m.2 (x 0)
  simpa using hm

/-- When `L` is Noetherian and `H` is a nilpotent Lie subalgebra of `L`, the zero root space
`L⁰ = LieAlgebra.rootSpace H (0 : H → R)` is nilpotent as a Lie module over `H`. -/
theorem isNilpotent_rootSpace_zero (H : LieSubalgebra R L) [LieRing.IsNilpotent H]
    [IsNoetherian R L] :
    LieModule.IsNilpotent H (LieAlgebra.rootSpace H (0 : H → R)) :=
  is_nilpotent_zero_weight_space (R := R) (L := H) (M := L)

end ZeroWeightSpaceNilpotent

/-! ### 2. Zero root space and Cartan subalgebra characterization (`paper.tex:534–575`) -/

section ZeroRootSpace

variable (H : LieSubalgebra R L) [LieRing.IsNilpotent H]

/-- Pointwise membership characterization of the zero root space
`L⁰ = LieAlgebra.rootSpace H (0 : H → R)`: an element `x : L` belongs to the zero root space if
and only if for every `y ∈ H`, some power of `ad_y` annihilates `x`. -/
theorem mem_rootSpace_zero_iff (x : L) :
    x ∈ LieAlgebra.rootSpace H (0 : H → R) ↔
      ∀ y : H, ∃ k : ℕ, (LieModule.toEnd R H L y ^ k) x = 0 := by
  simp [LieAlgebra.rootSpace, LieModule.mem_genWeightSpace]

/-- Uniform-exponent membership characterization of the zero root space: when `L` is Noetherian
over `R`, `x ∈ L⁰` if and only if there exists a single exponent `k : ℕ` such that
`(ad_y)^k(x) = 0` for all `y ∈ H`. -/
theorem mem_rootSpace_zero_iff_exists_forall [IsNoetherian R L] (x : L) :
    x ∈ LieAlgebra.rootSpace H (0 : H → R) ↔
      ∃ k : ℕ, ∀ y : H, (LieModule.toEnd R H L y ^ k) x = 0 := by
  constructor
  · intro hx
    let N : LieSubmodule R H L := LieAlgebra.rootSpace H (0 : H → R)
    have : LieModule.IsNilpotent H N := isNilpotent_rootSpace_zero H
    obtain ⟨k, hk⟩ := nilpotent_endo_of_nilpotent_module (R := R) (L := H) (M := N)
    refine ⟨k, fun y ↦ ?_⟩
    let f : Module.End R N := LieModule.toEnd R H N y
    let g : Module.End R L := LieModule.toEnd R H L y
    have hfg : g.comp (N : Submodule R L).subtype = (N : Submodule R L).subtype.comp f := rfl
    have happ :=
      DFunLike.congr_fun (Module.End.commute_pow_left_of_commute hfg k) ⟨x, hx⟩
    simpa [g, f, hk y] using happ
  · rintro ⟨k, hk⟩
    rw [mem_rootSpace_zero_iff]
    exact fun y ↦ ⟨k, hk y⟩

/-- Pointwise membership characterization of the zero root subalgebra
`LieAlgebra.zeroRootSubalgebra R L H`. -/
theorem mem_zero_root_subalgebra_iff (x : L) :
    x ∈ LieAlgebra.zeroRootSubalgebra R L H ↔
      ∀ y : H, ∃ k : ℕ, (LieModule.toEnd R H L y ^ k) x = 0 :=
  mem_rootSpace_zero_iff H x

/-- Uniform-exponent membership characterization of the zero root subalgebra
`LieAlgebra.zeroRootSubalgebra R L H` when `L` is Noetherian. -/
theorem mem_zero_root_subalgebra_iff_exists_forall [IsNoetherian R L] (x : L) :
    x ∈ LieAlgebra.zeroRootSubalgebra R L H ↔
      ∃ k : ℕ, ∀ y : H, (LieModule.toEnd R H L y ^ k) x = 0 :=
  mem_rootSpace_zero_iff_exists_forall H x

/-- A nilpotent Lie subalgebra `H` is always contained in its zero root subalgebra `L⁰`. -/
theorem le_zero_root_subalgebra :
    H ≤ LieAlgebra.zeroRootSubalgebra R L H := by
  intro x hx
  rw [mem_zero_root_subalgebra_iff]
  obtain ⟨k, hk⟩ := nilpotent_endo_of_nilpotent_module (R := R) (L := H) (M := H)
  intro y
  refine ⟨k, ?_⟩
  let f : Module.End R H := LieModule.toEnd R H H y
  let g : Module.End R L := LieModule.toEnd R H L y
  have hfg : g.comp (H : Submodule R L).subtype = (H : Submodule R L).subtype.comp f := rfl
  have happ :=
    DFunLike.congr_fun (Module.End.commute_pow_left_of_commute hfg k) ⟨x, hx⟩
  simpa [g, f, hk y] using happ

/-- The zero root subalgebra `LieAlgebra.zeroRootSubalgebra R L H` is always self-normalizing. -/
theorem normalizer_zero_root_subalgebra :
    (LieAlgebra.zeroRootSubalgebra R L H).normalizer =
      LieAlgebra.zeroRootSubalgebra R L H := by
  refine le_antisymm ?_ (LieSubalgebra.le_normalizer _)
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  rw [mem_zero_root_subalgebra_iff]
  rintro ⟨y, hy⟩
  have hxy := hx y (le_zero_root_subalgebra H hy)
  rw [mem_zero_root_subalgebra_iff] at hxy
  obtain ⟨k, hk⟩ := hxy ⟨y, hy⟩
  rw [← lie_skew, map_neg, neg_eq_zero] at hk
  refine ⟨k + 1, ?_⟩
  rw [pow_succ, mul_apply_eq_comp, LieModule.toEnd_apply_apply]
  exact hk

/-- If the zero root subalgebra `L⁰` equals `H`, then `H` is a Cartan subalgebra. -/
theorem is_cartan_of_zero_root_subalgebra_eq
    (h : LieAlgebra.zeroRootSubalgebra R L H = H) :
    H.IsCartanSubalgebra :=
  { nilpotent := inferInstance
    self_normalizing := by rw [← h]; exact normalizer_zero_root_subalgebra H }

end ZeroRootSpace

section CartanSubalgebra

/-- When `L` is Noetherian and `H` is a Cartan subalgebra, the zero root subalgebra `L⁰` equals
`H`, proved directly from the nilpotency of `L⁰` over `H` and
`exists_ne_zero_forall_lie_eq_zero`. -/
theorem zero_root_subalgebra_eq_of_is_cartan (H : LieSubalgebra R L) [IsNoetherian R L]
    [H.IsCartanSubalgebra] :
    LieAlgebra.zeroRootSubalgebra R L H = H := by
  refine le_antisymm ?_ (le_zero_root_subalgebra H)
  by_contra hnot
  let N : LieSubmodule R H L := LieAlgebra.rootSpace H (0 : H → R)
  let K : LieSubmodule R H N := H.toLieSubmodule.comap N.incl
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    apply hnot
    intro x hx
    have hmem : (⟨x, hx⟩ : N) ∈ K := htop.symm ▸ LieSubmodule.mem_top _
    exact hmem
  have : Nontrivial (N ⧸ K) := Submodule.Quotient.nontrivial_iff.mpr <| by
    intro htop
    exact hK_ne_top (LieSubmodule.toSubmodule_injective htop)
  have hN_nilp : LieModule.IsNilpotent H N := isNilpotent_rootSpace_zero H
  have hQ_nilp : LieModule.IsNilpotent H (N ⧸ K) := by
    obtain ⟨k, hk⟩ := (isNilpotent_iff_exists_forall_iteratedLie_eq_zero (L := H) (M := N)).mp
      hN_nilp
    refine (isNilpotent_iff_exists_forall_iteratedLie_eq_zero (L := H) (M := N ⧸ K)).mpr ⟨k, ?_⟩
    intro y q
    induction q using Submodule.Quotient.induction_on with
    | H n =>
      have hquot : ∀ {m : ℕ} (z : Fin m → H) (u : N),
          iteratedLie z (LieSubmodule.Quotient.mk (N := K) u) =
            LieSubmodule.Quotient.mk (N := K) (iteratedLie z u) := by
        intro m
        induction m with
        | zero => intro _ _; rfl
        | succ m ih =>
          intro z u
          simp only [iteratedLie_succ, ih]
          rfl
      rw [hquot, hk y n]
      exact Submodule.Quotient.mk_zero _
  obtain ⟨q, hq_ne, hq_kill⟩ := exists_ne_zero_forall_lie_eq_zero (L := H) (M := N ⧸ K)
  obtain ⟨⟨x, hxN⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hx_not_mem : x ∉ H := by
    intro hxH
    apply hq_ne
    exact (LieSubmodule.Quotient.mk_eq_zero (N := K)).mpr hxH
  have hx_norm : x ∈ H.normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff']
    intro y hyH
    have hzero : LieSubmodule.Quotient.mk (N := K) ⁅(⟨y, hyH⟩ : H), (⟨x, hxN⟩ : N)⁆ = 0 :=
      hq_kill ⟨y, hyH⟩
    exact (LieSubmodule.Quotient.mk_eq_zero (N := K)).mp hzero
  rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hx_norm
  exact hx_not_mem hx_norm

/-- Characterization of Cartan subalgebras via the zero root subalgebra: when `L` is Noetherian
and `H` is a nilpotent Lie subalgebra, `L⁰ = H` if and only if `H` is a Cartan subalgebra. -/
theorem zero_root_subalgebra_eq_iff_is_cartan (H : LieSubalgebra R L) [LieRing.IsNilpotent H]
    [IsNoetherian R L] :
    LieAlgebra.zeroRootSubalgebra R L H = H ↔ H.IsCartanSubalgebra :=
  ⟨is_cartan_of_zero_root_subalgebra_eq H, fun _ ↦ zero_root_subalgebra_eq_of_is_cartan H⟩

/-- Symmetric characterization of Cartan subalgebras via the zero root subalgebra: when `L` is
Noetherian and `H` is a nilpotent Lie subalgebra, `H = L⁰` if and only if `H` is a Cartan
subalgebra. -/
theorem eq_zero_root_subalgebra_iff_is_cartan (H : LieSubalgebra R L) [LieRing.IsNilpotent H]
    [IsNoetherian R L] :
    H = LieAlgebra.zeroRootSubalgebra R L H ↔ H.IsCartanSubalgebra := by
  rw [eq_comm, zero_root_subalgebra_eq_iff_is_cartan]

end CartanSubalgebra

end GeneralTheory

/-! ### 3. Intended-Domain Non-Vacuity Benchmarks on Canonical `TauCeti` Carriers -/

section CanonicalBenchmarks

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The canonical 3-dimensional Heisenberg Lie algebra `TauCeti.heisenberg R` is an associative Lie
ring (`IsAssociativeLieRing`), showing that associative Lie rings include non-abelian Lie rings
over every nontrivial commutative ring. -/
theorem heisenberg_isAssociativeLieRing (R : Type*) [CommRing R] :
    IsAssociativeLieRing (TauCeti.heisenberg R) := by
  rw [isAssociativeLieRing_iff_lie_lie_eq_zero]
  intro x y z
  exact TauCeti.lie_lie_heisenberg_eq_zero' y x z

/-- Over the non-field commutative ring `ℤ`, `TauCeti.heisenberg ℤ` is a Noetherian `ℤ`-module. -/
theorem heisenberg_int_isNoetherian : IsNoetherian ℤ (TauCeti.heisenberg ℤ) :=
  isNoetherian_of_linearEquiv (TauCeti.heisenbergEquivFun ℤ).symm

/-- Over the non-field commutative ring `ℤ`, `TauCeti.heisenberg ℤ` is non-abelian and acts
nilpotently on itself, witnessing Engel's theorem (`is_nilpotent_iff_forall`) over `ℤ`. -/
theorem heisenberg_int_actsNilpotently :
    ActsNilpotently ℤ (TauCeti.heisenberg ℤ) (TauCeti.heisenberg ℤ) :=
  actsNilpotently_of_isNilpotent

/-- Over `ℚ`, `TauCeti.heisenberg ℚ` is a non-abelian finite-dimensional Lie subalgebra of
`Module.End ℚ (Fin 3 → ℚ)` (via `Matrix.toLin'`) consisting of nilpotent endomorphisms, witnessing
traditional Engel's theorem part (b) with a concrete nonzero killed vector. -/
theorem heisenberg_rat_exists_killed_vec :
    ∃ m₀ : Fin 3 → ℚ, m₀ ≠ 0 ∧ ∀ x : TauCeti.heisenberg ℚ, ⁅x, m₀⁆ = 0 := by
  let e : Matrix (Fin 3) (Fin 3) ℚ ≃ₗ⁅ℚ⁆ Module.End ℚ (Fin 3 → ℚ) :=
    { Matrix.toLin' with
      map_lie' := fun {A B} ↦ by
        ext v i
        simp [LieRing.of_associative_ring_bracket] }
  let L : LieSubalgebra ℚ (Module.End ℚ (Fin 3 → ℚ)) :=
    (TauCeti.heisenberg ℚ).map e.toLieHom
  have hL : ∀ f ∈ L, _root_.IsNilpotent f := by
    rintro f ⟨A, hA, rfl⟩
    refine ⟨3, LinearMap.ext fun v ↦ ?_⟩
    have hmul : (A : Matrix (Fin 3) (Fin 3) ℚ) ^ 3 = 0 := by
      simpa [pow_succ, pow_zero, one_mul] using
        TauCeti.mul_mul_heisenberg_eq_zero (R := ℚ) ⟨A, hA⟩ ⟨A, hA⟩ ⟨A, hA⟩
    have hpow : ∀ n : ℕ, ((e.toLieHom A) ^ n) v = (A ^ n).mulVec v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
        change A.mulVec ((A ^ n).mulVec v) = (A * A ^ n).mulVec v
        rw [Matrix.mulVec_mulVec]
    change ((e.toLieHom A) ^ 3) v = 0
    rw [hpow 3, hmul, Matrix.zero_mulVec]
  obtain ⟨m₀, hm₀, hkill⟩ := engel_traditional_part_b_apply L hL
  refine ⟨m₀, hm₀, fun x ↦ ?_⟩
  exact hkill (e.toLieHom x.1) ⟨x.1, x.2, rfl⟩

/-- The integral special linear Lie algebra `sl (Fin 2) ℤ` is a Noetherian `ℤ`-module. -/
theorem slTwo_int_isNoetherian :
    IsNoetherian ℤ (LieAlgebra.SpecialLinear.sl (Fin 2) ℤ) :=
  inferInstance

/-- `sl (Fin 2) ℤ` is not nilpotent: the adjoint action of `h = E₀₀ - E₁₁` scales `e = E₀₁` by `2`
at every step, so `ad_h^k(e) = 2^k • e ≠ 0` for all `k`. -/
theorem slTwo_int_not_isNilpotent :
    ¬ LieRing.IsNilpotent (LieAlgebra.SpecialLinear.sl (Fin 2) ℤ) := by
  intro hnilp
  obtain ⟨k, hk⟩ := nilpotent_endo_of_nilpotent_module
    (R := ℤ) (L := LieAlgebra.SpecialLinear.sl (Fin 2) ℤ)
    (M := LieAlgebra.SpecialLinear.sl (Fin 2) ℤ)
  let h : LieAlgebra.SpecialLinear.sl (Fin 2) ℤ :=
    LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℤ)
  let e : LieAlgebra.SpecialLinear.sl (Fin 2) ℤ :=
    LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℤ)
  have hhe : ⁅h, e⁆ = (2 : ℤ) • e := by
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    fin_cases i <;> fin_cases j <;> simp [h, e]
  have hpow : ∀ n : ℕ,
      ((LieModule.toEnd ℤ (LieAlgebra.SpecialLinear.sl (Fin 2) ℤ)
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℤ) h) ^ n) e = ((2 : ℤ) ^ n) • e := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_zsmul, LieModule.toEnd_apply_apply, hhe,
        smul_smul, pow_succ]
  have hzero := congrArg (fun f : Module.End ℤ _ ↦ (f e).val 0 1) (hk h)
  rw [hpow k] at hzero
  simp [e, LieAlgebra.SpecialLinear.val_single] at hzero

/-- The diagonal subalgebra `TauCeti.slTwoDiagonalCartan ℤ` of `sl (Fin 2) ℤ` is nontrivial
(`≠ ⊥`). -/
theorem slTwoDiagonalCartan_int_ne_bot :
    TauCeti.slTwoDiagonalCartan ℤ ≠ ⊥ := by
  intro hbot
  have hmem : LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℤ) ∈
      TauCeti.slTwoDiagonalCartan ℤ :=
    TauCeti.singleSubSingle_mem_slTwoDiagonalCartan 1
  rw [hbot, LieSubalgebra.mem_bot] at hmem
  have hval := congrArg (fun x : LieAlgebra.SpecialLinear.sl (Fin 2) ℤ ↦ x.val 0 0) hmem
  simp [LieAlgebra.SpecialLinear.val_singleSubSingle] at hval

/-- The diagonal subalgebra `TauCeti.slTwoDiagonalCartan ℤ` of `sl (Fin 2) ℤ` is a proper
subalgebra (`≠ ⊤`). -/
theorem slTwoDiagonalCartan_int_ne_top :
    TauCeti.slTwoDiagonalCartan ℤ ≠ ⊤ := by
  intro htop
  have hmem : LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℤ) ∈
      TauCeti.slTwoDiagonalCartan ℤ := by
    rw [htop]
    trivial
  have hdiag := TauCeti.mem_slTwoDiagonalCartan_iff_isDiag.mp hmem (zero_ne_one' (Fin 2))
  simp [LieAlgebra.SpecialLinear.val_single] at hdiag

/-- Over the non-field commutative ring `ℤ`, `TauCeti.slTwoDiagonalCartan ℤ` is a proper,
nontrivial Cartan subalgebra of the non-nilpotent Noetherian Lie algebra `sl (Fin 2) ℤ`. -/
theorem slTwoDiagonalCartan_int_isCartan :
    (TauCeti.slTwoDiagonalCartan ℤ).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx ↦ ?_) (LieSubalgebra.le_normalizer _)
    have hh : LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℤ) ∈
        TauCeti.slTwoDiagonalCartan ℤ :=
      TauCeti.singleSubSingle_mem_slTwoDiagonalCartan 1
    have hlie := TauCeti.mem_slTwoDiagonalCartan_iff_isDiag.mp
      ((LieSubalgebra.mem_normalizer_iff' _ x).mp hx _ hh)
    have h01 := hlie (zero_ne_one' (Fin 2))
    have h10 := hlie (one_ne_zero' (Fin 2))
    have hx01 : x.val 0 1 = 0 := by
      have h' : ((LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℤ)).val * x.val -
          x.val * (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℤ)).val) 0 1 = 0 :=
        h01
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
        LieAlgebra.SpecialLinear.val_singleSubSingle] at h'
      norm_num at h'
      omega
    have hx10 : x.val 1 0 = 0 := by
      have h' : ((LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℤ)).val * x.val -
          x.val * (LieAlgebra.SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℤ)).val) 1 0 = 0 :=
        h10
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
        LieAlgebra.SpecialLinear.val_singleSubSingle] at h'
      norm_num at h'
      omega
    refine TauCeti.mem_slTwoDiagonalCartan_iff_isDiag.mpr fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption

/-- Non-vacuity witness for `zero_root_subalgebra_eq_iff_is_cartan` over the non-field commutative
ring `ℤ`: the zero root subalgebra of the proper Cartan subalgebra `TauCeti.slTwoDiagonalCartan ℤ`
in the non-nilpotent Noetherian Lie algebra `sl (Fin 2) ℤ` equals
`TauCeti.slTwoDiagonalCartan ℤ`. -/
theorem slTwoDiagonalCartan_int_zeroRootSubalgebra_eq :
    LieAlgebra.zeroRootSubalgebra ℤ (LieAlgebra.SpecialLinear.sl (Fin 2) ℤ)
      (TauCeti.slTwoDiagonalCartan ℤ) = TauCeti.slTwoDiagonalCartan ℤ :=
  (zero_root_subalgebra_eq_iff_is_cartan (R := ℤ)
    (L := LieAlgebra.SpecialLinear.sl (Fin 2) ℤ)
    (TauCeti.slTwoDiagonalCartan ℤ)).mpr slTwoDiagonalCartan_int_isCartan

end CanonicalBenchmarks

end Papers.arxiv_2304_10424
