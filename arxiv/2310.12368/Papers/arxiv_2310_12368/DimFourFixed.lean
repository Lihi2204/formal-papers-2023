module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangjiang Wei, Yi Ming Zou, "Isomorphism
   classes of idempotent evolution algebras", arXiv:2310.12368,
   https://arxiv.org/abs/2310.12368, DOI: https://doi.org/10.1016/j.laa.2023.06.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12368.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Dimension-Four Fixed-Point Counts for the Identity Partition `{1, 1, 1, 1}`

Support characterization, multiset vanishing criterion, complete classification of multiset
squaring-invariant torus tuples `t ∈ T_4`, exact fixed-point cardinalities `b({1, 1, 1, 1}, t)`
and tuple multiplicities, and the closed-form Burnside contribution `B({1, 1, 1, 1})` and
normalized term `b_0 = B({1, 1, 1, 1}) / (q - 1)^4` for Section 6.1 of Yangjiang Wei and Yi Ming
Zou, *Isomorphism classes of idempotent evolution algebras* (`arXiv:2310.12368v1`, Linear Algebra
Appl., 2023), formalized under standard Lean axioms.

## Main declarations

- **Fixed-point support and multiset vanishing**: `mem_fixedBy_part1111_iff`,
  `mem_fixedBy_part1111_iff_support`, `fixedByPart1111PermEquiv`,
  `fixedMatrixCount_part1111_comp_perm`, `fixedMatrixCount_part1111_eq_zero_of_map_ne`
- **Multiset-invariant torus configurations**: `IsConfig61a`, `IsConfig61b`, `IsConfig61c1`,
  `IsConfig61d11`, `IsConfig61d12`, `IsConfig61d13`, `map_univ_eq_sq_iff`
- **Fixed-point counts for each configuration**: `fixedMatrixCount_part1111_one`,
  `fixedMatrixCount_of_isConfig61a`, `fixedMatrixCount_of_isConfig61b`,
  `fixedMatrixCount_of_isConfig61c1`, `fixedMatrixCount_of_isConfig61d11`,
  `fixedMatrixCount_of_isConfig61d12`, `fixedMatrixCount_of_isConfig61d13`
- **Configuration tuple counts over finite fields**: `card_filter_isConfig61a`,
  `card_filter_isConfig61b`, `card_filter_isConfig61c1`, `card_filter_isConfig61d11`,
  `card_filter_isConfig61d12`, `card_filter_isConfig61d13`
- **Partition contribution `B({1, 1, 1, 1})` and normalized term `b_0`**:
  `sum_fixedMatrixCount_part1111`, `partitionContribution_part1111`,
  `partitionContribution_part1111_div`, `partitionContribution_part1111_of_not_dvd`

## Source correspondence

- `main.tex` (`arXiv:2310.12368v1`):
  - Section 6.1 (`\label{e611}`, Cases (6.1c2), (6.1d2), (6.1d3)): `mem_fixedBy_part1111_iff`,
    `mem_fixedBy_part1111_iff_support`, `fixedMatrixCount_part1111_eq_zero_of_map_ne`.
  - Section 6.1, Case (6.1a): `IsConfig61a`, `card_filter_isConfig61a`,
    `fixedMatrixCount_part1111_one`, `fixedMatrixCount_of_isConfig61a`.
  - Section 6.1, Case (6.1b): `IsConfig61b`, `card_filter_isConfig61b`,
    `fixedMatrixCount_of_isConfig61b`.
  - Section 6.1, Case (6.1c1): `IsConfig61c1`, `card_filter_isConfig61c1`,
    `fixedMatrixCount_of_isConfig61c1`.
  - Section 6.1, Case (6.1d1.1): `IsConfig61d11`, `card_filter_isConfig61d11`,
    `fixedMatrixCount_of_isConfig61d11`.
  - Section 6.1, Case (6.1d1.2): `IsConfig61d12`, `card_filter_isConfig61d12`,
    `fixedMatrixCount_of_isConfig61d12`.
  - Section 6.1, Case (6.1d1.3): `IsConfig61d13`, `card_filter_isConfig61d13`,
    `fixedMatrixCount_of_isConfig61d13`.
  - Section 6.1 & Summary: `sum_fixedMatrixCount_part1111`,
    `partitionContribution_part1111`, `partitionContribution_part1111_div`,
    `partitionContribution_part1111_of_not_dvd`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2310_12368

open scoped BigOperators Matrix

/-! ### 1. Fixed-point support equation, permutation symmetry, and multiset vanishing -/

section SupportAndVanishing

/-- Entrywise fixed-point equation for `μ = {1, 1, 1, 1}` over a commutative ring `R`:
`A ∈ GL_4(R)` is fixed by `monomialElem (permOfPartition part1111) t` iff
`t_i A_{ij} = A_{ij} t_j^2` for all `i, j`. -/
theorem mem_fixedBy_part1111_iff {R : Type u} [CommRing R]
    (t : Fin 4 → Rˣ) (A : GL (Fin 4) R) :
    A ∈ MulAction.fixedBy (GL (Fin 4) R)
        (MulOpposite.op (monomialElem (permOfPartition part1111) t)) ↔
      ∀ i j : Fin 4, (t i : R) * A.val i j = A.val i j * (t j : R) ^ 2 := by
  rw [permOfPartition_part1111, mem_fixedBy_monomialElem_iff]; rfl

/-- Support characterization of `A ∈ GL_4(F)` fixed by `monomialElem 1 t` over a field `F`:
every nonzero entry `A_{ij} ≠ 0` satisfies `t_i = t_j^2`. -/
theorem mem_fixedBy_part1111_iff_support {F : Type u} [Field F]
    (t : Fin 4 → Fˣ) (A : GL (Fin 4) F) :
    A ∈ MulAction.fixedBy (GL (Fin 4) F)
        (MulOpposite.op (monomialElem (permOfPartition part1111) t)) ↔
      ∀ i j : Fin 4, A.val i j ≠ 0 → t i = t j ^ 2 := by
  rw [mem_fixedBy_part1111_iff]
  refine forall₂_congr fun i j ↦ ⟨fun h hij ↦ ?_, fun h ↦ ?_⟩
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact mul_right_cancel₀ hij (by linear_combination h)
  · by_cases hij : A.val i j = 0
    · simp [hij]
    · have ht : (t i : F) = (t j : F) ^ 2 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (h hij)
      rw [ht, mul_comm]

private lemma permMatrix_conj_apply {F : Type u} [Field F]
    (τ : Equiv.Perm (Fin 4)) (M : Matrix (Fin 4) (Fin 4) F) (i j : Fin 4) :
    (permMatrix 4 F τ * M * permMatrix 4 F τ⁻¹) i j = M (τ⁻¹ i) (τ⁻¹ j) := by
  simp only [Matrix.mul_apply, permMatrix_apply, Equiv.Perm.inv_def]
  rw [Finset.sum_eq_single (τ.symm j)]
  · rw [Finset.sum_eq_single (τ.symm i)]
    · simp
    · intro k _ hk; simp [show i ≠ τ k from fun h ↦ hk (by simpa using congrArg τ.symm h.symm)]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro k _ hk; simp [hk]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Conjugation by `permGL 4 F τ` identifies the fixed-point set of `t ∘ τ` with that of `t`. -/
def fixedByPart1111PermEquiv {F : Type u} [Field F]
    (t : Fin 4 → Fˣ) (τ : Equiv.Perm (Fin 4)) :
    MulAction.fixedBy (GL (Fin 4) F)
        (MulOpposite.op (monomialElem (permOfPartition part1111) (t ∘ τ))) ≃
      MulAction.fixedBy (GL (Fin 4) F)
        (MulOpposite.op (monomialElem (permOfPartition part1111) t)) where
  toFun A := ⟨permGL 4 F τ * A.1 * (permGL 4 F τ)⁻¹, by
    rw [mem_fixedBy_part1111_iff_support]
    have hA := (mem_fixedBy_part1111_iff_support (t ∘ τ) A.1).mp A.2
    intro i j hij
    have heq : (permGL 4 F τ * A.1 * (permGL 4 F τ)⁻¹).val i j = A.1.val (τ⁻¹ i) (τ⁻¹ j) := by
      rw [Units.val_mul, Units.val_mul, permGL_val, permGL_inv_val]
      exact permMatrix_conj_apply τ A.1.val i j
    rw [heq] at hij
    simpa [Function.comp_apply] using hA (τ⁻¹ i) (τ⁻¹ j) hij⟩
  invFun B := ⟨(permGL 4 F τ)⁻¹ * B.1 * permGL 4 F τ, by
    rw [mem_fixedBy_part1111_iff_support]
    have hB := (mem_fixedBy_part1111_iff_support t B.1).mp B.2
    intro i j hij
    have heq : ((permGL 4 F τ)⁻¹ * B.1 * permGL 4 F τ).val i j = B.1.val (τ i) (τ j) := by
      rw [Units.val_mul, Units.val_mul, permGL_inv_val, permGL_val]
      simpa using permMatrix_conj_apply τ⁻¹ B.1.val i j
    rw [heq] at hij
    simpa [Function.comp_apply] using hB (τ i) (τ j) hij⟩
  left_inv A := by ext : 1; simp [mul_assoc]
  right_inv B := by ext : 1; simp [mul_assoc]

/-- Reindexing `t` by any permutation `τ ∈ S_4` preserves `fixedMatrixCount F part1111 t`. -/
theorem fixedMatrixCount_part1111_comp_perm {F : Type u} [Field F]
    (t : Fin 4 → Fˣ) (τ : Equiv.Perm (Fin 4)) :
    fixedMatrixCount F part1111 (t ∘ τ) = fixedMatrixCount F part1111 t := by
  rw [fixedMatrixCount_def, fixedMatrixCount_def]
  exact Nat.card_congr (fixedByPart1111PermEquiv t τ)

/-- Multiset vanishing lemma for `μ = {1, 1, 1, 1}` over any field `F`: if the multisets
`{t_1, t_2, t_3, t_4}` and `{t_1^2, t_2^2, t_3^2, t_4^2}` differ, then `b({1, 1, 1, 1}, t) = 0`. -/
theorem fixedMatrixCount_part1111_eq_zero_of_map_ne {F : Type u} [Field F]
    {t : Fin 4 → Fˣ}
    (hne : Finset.univ.val.map t ≠ Finset.univ.val.map fun j : Fin 4 ↦ t j ^ 2) :
    fixedMatrixCount F part1111 t = 0 := by
  classical
  rw [fixedMatrixCount_def, Nat.card_eq_zero]
  refine Or.inl ⟨fun ⟨A, hA⟩ ↦ hne ?_⟩
  have hsupp := (mem_fixedBy_part1111_iff_support t A).mp hA
  refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr fun v ↦ ?_) (by simp)
  have hcount : ∀ f : Fin 4 → Fˣ,
      (Finset.univ.val.map f).count v = (Finset.univ.filter fun i : Fin 4 ↦ f i = v).card :=
    fun f ↦ by
      rw [Multiset.count_map]; simp only [Finset.card_def, Finset.filter_val]
      exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
  rw [hcount t, hcount (fun j : Fin 4 ↦ t j ^ 2)]
  set S : Finset (Fin 4) := Finset.univ.filter fun i : Fin 4 ↦ t i = v
  set T : Finset (Fin 4) := Finset.univ.filter fun j : Fin 4 ↦ t j ^ 2 = v
  let φ : (S → F) →ₗ[F] (T → F) := {
    toFun := fun c j ↦ ∑ i : S, c i * A.val i.1 j.1
    map_add' := fun _ _ ↦ funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ funext fun _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  }
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    let cExt : Fin 4 → F := fun i ↦ if hi : i ∈ S then c ⟨i, hi⟩ else 0
    have hrow : ∀ j : Fin 4, ∑ i : Fin 4, cExt i * A.val i j = 0 := fun j ↦ by
      by_cases hj : j ∈ T
      · have hcj : ∑ i : S, c i * A.val i.1 j = 0 := congrFun hc ⟨j, hj⟩
        rw [← (Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ by simp [cExt, hiS]),
          ← Finset.sum_attach S, ← Finset.univ_eq_attach]
        simpa [cExt] using hcj
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hiS : i ∈ S
        · have hAij : A.val i j = 0 := by
            by_contra hnz
            exact hj (Finset.mem_filter.mpr
              ⟨Finset.mem_univ j, (Finset.mem_filter.mp hiS).2 ▸ (hsupp i j hnz).symm⟩)
          simp [hAij]
        · simp [cExt, hiS]
    have hcExt : ∀ k : Fin 4, cExt k = 0 := fun k ↦ by
      have hmul : ∑ j : Fin 4, (∑ i : Fin 4, cExt i * A.val i j) * A.inv j k = 0 := by
        simp [hrow]
      have hswap : ∑ j : Fin 4, (∑ i : Fin 4, cExt i * A.val i j) * A.inv j k = cExt k := by
        calc ∑ j : Fin 4, (∑ i : Fin 4, cExt i * A.val i j) * A.inv j k
            = ∑ i : Fin 4, cExt i * (A.val * A.inv) i k := by
              simp_rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
              exact Finset.sum_comm
          _ = ∑ i : Fin 4, cExt i * (1 : Matrix (Fin 4) (Fin 4) F) i k := by rw [A.val_inv]
          _ = cExt k := by
              rw [Finset.sum_eq_single k]
              · simp
              · intro i _ hik; simp [hik]
              · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [← hswap, hmul]
    funext i; simpa [cExt, i.2] using hcExt i.1
  have hle := LinearMap.finrank_le_finrank_of_injective hφ_inj
  simpa [Module.finrank_fintype_fun_eq_card] using hle

end SupportAndVanishing

/-! ### 2. Classification of multiset squaring-invariant tuples `t ∈ T_4` -/

section Classification

private lemma exists_perm_of_map_univ_eq {n : ℕ} {α : Type*} (f g : Fin n → α)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, f (σ i) = g i := by
  induction n with
  | zero => exact ⟨1, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
      classical
      have huniv : ∀ u : Fin (n + 1) → α,
          Finset.univ.val.map u = u 0 ::ₘ Finset.univ.val.map (u ∘ Fin.succ) := fun u ↦ by
        rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
        rfl
      have hmem : g 0 ∈ Finset.univ.val.map f := by
        rw [h, huniv g]; exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_map.mp hmem with ⟨k, -, hfk⟩
      let τ₀ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k
      have hmap_swap : Finset.univ.val.map (f ∘ τ₀) = Finset.univ.val.map f := by
        rw [← Multiset.map_map]; simp
      have h0 : (f ∘ τ₀) 0 = g 0 := by simpa [τ₀] using hfk
      have hsucc :
          Finset.univ.val.map ((f ∘ τ₀) ∘ Fin.succ) = Finset.univ.val.map (g ∘ Fin.succ) := by
        have hcons : (f ∘ τ₀) 0 ::ₘ Finset.univ.val.map ((f ∘ τ₀) ∘ Fin.succ) =
            g 0 ::ₘ Finset.univ.val.map (g ∘ Fin.succ) := by
          rw [← huniv (f ∘ τ₀), ← huniv g, hmap_swap, h]
        rw [h0] at hcons
        exact (Multiset.cons_inj_right (g 0)).mp hcons
      rcases ih ((f ∘ τ₀) ∘ Fin.succ) (g ∘ Fin.succ) hsucc with ⟨σ', hσ'⟩
      refine ⟨τ₀ * Equiv.Perm.decomposeFin.symm (0, σ'), fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i⟩
      · simpa [Equiv.Perm.mul_apply] using h0
      · simpa [Equiv.Perm.mul_apply, Function.comp_apply,
          Equiv.Perm.decomposeFin_symm_apply_succ] using hσ' j

/-- Trivial squaring-invariant `4`-tuple configuration in `T_4`: all four entries of `t` equal
`1`. -/
def IsConfig61a {F : Type u} [Field F] (t : Fin 4 → Fˣ) : Prop :=
  t = 1

theorem isConfig61a_iff {F : Type u} [Field F] (t : Fin 4 → Fˣ) :
    IsConfig61a t ↔ t = 1 := Iff.rfl

/-- Mixed identity and cube-root configuration in `T_4`: two entries equal `1` and the other two
are the two distinct primitive `3`-rd roots of unity in `Fˣ`. -/
def IsConfig61b {F : Type u} [Field F] (t : Fin 4 → Fˣ) : Prop :=
  ∃ ω : Fˣ, orderOf ω = 3 ∧ Finset.univ.val.map t = {1, 1, ω, ω ^ 2}

theorem isConfig61b_iff {F : Type u} [Field F] (t : Fin 4 → Fˣ) :
    IsConfig61b t ↔ ∃ ω : Fˣ, orderOf ω = 3 ∧ Finset.univ.val.map t = {1, 1, ω, ω ^ 2} := Iff.rfl

/-- Primitive `7`-th root `3`-cycle configuration in `T_4`: one entry equals `1` and the other
three are primitive `7`-th roots of unity in a squaring `3`-cycle `{ζ, ζ^2, ζ^4}`. -/
def IsConfig61c1 {F : Type u} [Field F] (t : Fin 4 → Fˣ) : Prop :=
  ∃ ζ : Fˣ, orderOf ζ = 7 ∧ Finset.univ.val.map t = {1, ζ, ζ ^ 2, ζ ^ 4}

theorem isConfig61c1_iff {F : Type u} [Field F] (t : Fin 4 → Fˣ) :
    IsConfig61c1 t ↔ ∃ ζ : Fˣ, orderOf ζ = 7 ∧ Finset.univ.val.map t = {1, ζ, ζ ^ 2, ζ ^ 4} :=
  Iff.rfl

/-- Paired primitive cube-root configuration in `T_4`: two entries equal one primitive `3`-rd root
of unity `ω` and the other two equal `ω^2`. -/
def IsConfig61d11 {F : Type u} [Field F] (t : Fin 4 → Fˣ) : Prop :=
  ∃ ω : Fˣ, orderOf ω = 3 ∧ Finset.univ.val.map t = {ω, ω, ω ^ 2, ω ^ 2}

theorem isConfig61d11_iff {F : Type u} [Field F] (t : Fin 4 → Fˣ) :
    IsConfig61d11 t ↔ ∃ ω : Fˣ, orderOf ω = 3 ∧ Finset.univ.val.map t = {ω, ω, ω ^ 2, ω ^ 2} :=
  Iff.rfl

/-- Primitive `5`-th root `4`-cycle configuration in `T_4`: the four entries are the four distinct
primitive `5`-th roots of unity `{ζ, ζ^2, ζ^4, ζ^3}` in a squaring `4`-cycle. -/
def IsConfig61d12 {F : Type u} [Field F] (t : Fin 4 → Fˣ) : Prop :=
  ∃ ζ : Fˣ, orderOf ζ = 5 ∧ Finset.univ.val.map t = {ζ, ζ ^ 2, ζ ^ 4, ζ ^ 3}

theorem isConfig61d12_iff {F : Type u} [Field F] (t : Fin 4 → Fˣ) :
    IsConfig61d12 t ↔ ∃ ζ : Fˣ, orderOf ζ = 5 ∧ Finset.univ.val.map t = {ζ, ζ ^ 2, ζ ^ 4, ζ ^ 3} :=
  Iff.rfl

/-- Primitive `15`-th root `4`-cycle configuration in `T_4`: the four entries are four distinct
primitive `15`-th roots of unity `{ζ, ζ^2, ζ^4, ζ^8}` in a squaring `4`-cycle. -/
def IsConfig61d13 {F : Type u} [Field F] (t : Fin 4 → Fˣ) : Prop :=
  ∃ ζ : Fˣ, orderOf ζ = 15 ∧ Finset.univ.val.map t = {ζ, ζ ^ 2, ζ ^ 4, ζ ^ 8}

theorem isConfig61d13_iff {F : Type u} [Field F] (t : Fin 4 → Fˣ) :
    IsConfig61d13 t ↔
      ∃ ζ : Fˣ, orderOf ζ = 15 ∧ Finset.univ.val.map t = {ζ, ζ ^ 2, ζ ^ 4, ζ ^ 8} := Iff.rfl

private lemma orderOf_pow_eq_of_coprime {G : Type*} [Group G] {x : G} {d k : ℕ}
    (hx : orderOf x = d) (hcop : d.Coprime k) : orderOf (x ^ k) = d := by
  rw [Nat.Coprime.orderOf_pow (by simpa [hx] using hcop), hx]

private lemma pow_orderOf_eq_one {G : Type*} [Group G] {x : G} {d : ℕ} (hx : orderOf x = d) :
    x ^ d = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (by rw [hx])

private lemma pow_pred_eq_one {G : Type*} [Group G] {x : G} {m : ℕ} (h : x ^ (m + 1) = x) :
    x ^ m = 1 :=
  mul_left_cancel (a := x) (by rw [← pow_succ', h, mul_one])

private lemma sq_eq_self_imp_one {G : Type*} [Group G] {x : G} (hx : x ^ 2 = x) : x = 1 := by
  simpa using pow_pred_eq_one (m := 1) hx

private lemma pow_ne_of_ne_lt {G : Type*} [Group G] {ζ : G} {d a b : ℕ}
    (hζ : orderOf ζ = d) (ha : a < d) (hb : b < d) (hne : a ≠ b) : ζ ^ a ≠ ζ ^ b := by
  have hlt : ∀ {x y : ℕ}, x < y → y < d → ζ ^ x ≠ ζ ^ y := fun {x y} hxy hy heq ↦ by
    have h1 : ζ ^ (y - x) = 1 := mul_left_cancel (a := ζ ^ x)
      (by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hxy), heq, mul_one])
    have hle : d ≤ y - x := Nat.le_of_dvd (by omega) (hζ ▸ orderOf_dvd_iff_pow_eq_one.mpr h1)
    omega
  exact (lt_or_gt_of_ne hne).elim (fun h ↦ hlt h hb) (fun h ↦ (hlt h ha).symm)

private lemma map_univ_fin4_eq {α : Type*} (f : Fin 4 → α) :
    Finset.univ.val.map f = {f 0, f 1, f 2, f 3} := by
  have huniv : (Finset.univ : Finset (Fin 4)).val = {0, 1, 2, 3} := by decide
  rw [huniv]; simp [Multiset.insert_eq_cons]

private lemma map_univ_comp_perm {n : ℕ} {α : Type*} (f : Fin n → α) (τ : Equiv.Perm (Fin n)) :
    Finset.univ.val.map (f ∘ τ) = Finset.univ.val.map f := by
  rw [← Multiset.map_map]; simp

private lemma ms4_swap23 {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Multiset α) = {a, b, d, c} := by
  simp only [Multiset.insert_eq_cons]; rw [Multiset.cons_inj_right, Multiset.cons_inj_right]
  exact Multiset.cons_swap c d 0

private lemma ms4_swap12 {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Multiset α) = {a, c, b, d} := by
  simp only [Multiset.insert_eq_cons]; rw [Multiset.cons_inj_right]
  exact Multiset.cons_swap b c {d}

private lemma ms4_swap01 {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Multiset α) = {b, a, c, d} := by
  simp only [Multiset.insert_eq_cons]; exact Multiset.cons_swap a b (c ::ₘ {d})

private lemma ms4_rot3 {α : Type*} (a b c d : α) : ({a, b, c, d} : Multiset α) = {a, c, d, b} :=
  (ms4_swap12 a b c d).trans (ms4_swap23 a c b d)

private lemma ms4_rot4 {α : Type*} (a b c d : α) : ({a, b, c, d} : Multiset α) = {b, c, d, a} :=
  (ms4_swap01 a b c d).trans (ms4_rot3 b a c d)

private lemma ms4_swap_blocks {α : Type*} (a b c d : α) :
    ({a, b, c, d} : Multiset α) = {c, d, a, b} :=
  (ms4_rot4 a b c d).trans (ms4_rot4 b c d a)

private lemma cube_roots_dichotomy {F : Type u} [Field F] {a b : Fˣ}
    (ha : orderOf a = 3) (hb : orderOf b = 3) : b = a ∨ b = a ^ 2 := by
  have ha3 : (a : F) ^ 3 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (pow_orderOf_eq_one ha)
  have hb3 : (b : F) ^ 3 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (pow_orderOf_eq_one hb)
  have ha1 : (a : F) ≠ 1 := fun h ↦ by
    have h1 : a = 1 := Units.ext h; rw [h1, orderOf_one] at ha; omega
  have hb1 : (b : F) ≠ 1 := fun h ↦ by
    have h1 : b = 1 := Units.ext h; rw [h1, orderOf_one] at hb; omega
  have hqa : (a : F) ^ 2 + (a : F) + 1 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr ha1) (by linear_combination ha3)
  have hqb : (b : F) ^ 2 + (b : F) + 1 = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr hb1) (by linear_combination hb3)
  have hprod : ((b : F) - (a : F)) * ((b : F) - (a : F) ^ 2) = 0 := by
    linear_combination hqb - (b : F) * hqa + ha3
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (Units.ext (sub_eq_zero.mp h))
  · exact Or.inr (Units.ext (by simpa [Units.val_pow_eq_pow_val] using sub_eq_zero.mp h))

private lemma eq_one_of_comp_eq_one {F : Type u} [Field F] {t : Fin 4 → Fˣ}
    {τ : Equiv.Perm (Fin 4)}
    (h0 : (t ∘ τ) 0 = 1) (h1 : (t ∘ τ) 1 = 1) (h2 : (t ∘ τ) 2 = 1) (h3 : (t ∘ τ) 3 = 1) :
    t = 1 := by
  have hall : ∀ i : Fin 4, (t ∘ τ) i = 1 := fun i ↦ by fin_cases i <;> assumption
  funext k; simpa [Function.comp_apply] using hall (τ⁻¹ k)

private lemma perm_fin4_conj_reps (σ : Equiv.Perm (Fin 4)) :
    ∃ τ : Equiv.Perm (Fin 4),
      τ * 1 * τ⁻¹ = σ ∨ τ * Equiv.swap 2 3 * τ⁻¹ = σ ∨
        τ * (Equiv.swap 1 2 * Equiv.swap 2 3) * τ⁻¹ = σ ∨
        τ * (Equiv.swap 0 1 * Equiv.swap 2 3) * τ⁻¹ = σ ∨
        τ * finRotate 4 * τ⁻¹ = σ := by
  revert σ; decide

private lemma sum_orderOf_of_isConfig {F : Type u} [Field F] {t : Fin 4 → Fˣ} :
    (IsConfig61a t → ∑ i : Fin 4, orderOf (t i) = 4) ∧
      (IsConfig61b t → ∑ i : Fin 4, orderOf (t i) = 8) ∧
      (IsConfig61c1 t → ∑ i : Fin 4, orderOf (t i) = 22) ∧
      (IsConfig61d11 t → ∑ i : Fin 4, orderOf (t i) = 12) ∧
      (IsConfig61d12 t → ∑ i : Fin 4, orderOf (t i) = 20) ∧
      (IsConfig61d13 t → ∑ i : Fin 4, orderOf (t i) = 60) := by
  have hsum : ∀ s : Multiset Fˣ, Finset.univ.val.map t = s →
      ∑ i : Fin 4, orderOf (t i) = (s.map orderOf).sum := fun s hs ↦ by
    rw [Finset.sum_eq_multiset_sum, ← hs, Multiset.map_map]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; simp
  · rintro ⟨ω, hω, ht⟩; rw [hsum _ ht]
    simp [hω, orderOf_pow_eq_of_coprime hω (k := 2) (by decide)]
  · rintro ⟨ζ, hζ, ht⟩; rw [hsum _ ht]
    simp [hζ, orderOf_pow_eq_of_coprime hζ (k := 2) (by decide),
      orderOf_pow_eq_of_coprime hζ (k := 4) (by decide)]
  · rintro ⟨ω, hω, ht⟩; rw [hsum _ ht]
    simp [hω, orderOf_pow_eq_of_coprime hω (k := 2) (by decide)]
  · rintro ⟨ζ, hζ, ht⟩; rw [hsum _ ht]
    simp [hζ, orderOf_pow_eq_of_coprime hζ (k := 2) (by decide),
      orderOf_pow_eq_of_coprime hζ (k := 4) (by decide),
      orderOf_pow_eq_of_coprime hζ (k := 3) (by decide)]
  · rintro ⟨ζ, hζ, ht⟩; rw [hsum _ ht]
    simp [hζ, orderOf_pow_eq_of_coprime hζ (k := 2) (by decide),
      orderOf_pow_eq_of_coprime hζ (k := 4) (by decide),
      orderOf_pow_eq_of_coprime hζ (k := 8) (by decide)]

/-- Complete bidirectional classification of all `t : Fin 4 → Fˣ` over an arbitrary field `F`
whose entry multiset is invariant under squaring: `{t_1, t_2, t_3, t_4} = {t_1^2, t_2^2, t_3^2,
t_4^2}` holds iff `t` belongs to one of the six mutually disjoint squaring-invariant tuple
configurations `IsConfig61a` through `IsConfig61d13`. -/
theorem map_univ_eq_sq_iff {F : Type u} [Field F] (t : Fin 4 → Fˣ) :
    Finset.univ.val.map t = Finset.univ.val.map (fun j : Fin 4 ↦ t j ^ 2) ↔
      IsConfig61a t ∨ IsConfig61b t ∨ IsConfig61c1 t ∨
        IsConfig61d11 t ∨ IsConfig61d12 t ∨ IsConfig61d13 t := by
  constructor
  · intro hmap
    rcases exists_perm_of_map_univ_eq t (fun j ↦ t j ^ 2) hmap with ⟨σ, hσ⟩
    rcases perm_fin4_conj_reps σ with ⟨τ, hconj⟩
    set s : Fin 4 → Fˣ := t ∘ τ
    have conj_rel : ∀ ρ : Equiv.Perm (Fin 4), τ * ρ * τ⁻¹ = σ →
        ∀ i : Fin 4, s (ρ i) = s i ^ 2 := fun ρ hρ i ↦ by
      have hρi : σ (τ i) = τ (ρ i) := by rw [← hρ]; simp [Equiv.Perm.mul_apply]
      simpa [s, Function.comp_apply, hρi] using hσ (τ i)
    have p3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    have p7 : Fact (Nat.Prime 7) := ⟨by decide⟩
    rcases hconj with h1 | h12 | h13 | h22 | h4
    · have hτ := conj_rel 1 h1
      exact Or.inl (funext fun k ↦ by
        simpa [s, Function.comp_apply] using sq_eq_self_imp_one (hτ (τ⁻¹ k)).symm)
    · have hτ := conj_rel (Equiv.swap 2 3) h12
      have hp0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
      have hp1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
      have hp2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
      have hp3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
      have hs0 : s 0 = 1 := sq_eq_self_imp_one (by simpa [hp0] using (hτ 0).symm)
      have hs1 : s 1 = 1 := sq_eq_self_imp_one (by simpa [hp1] using (hτ 1).symm)
      have hs23 : s 3 = s 2 ^ 2 := by simpa [hp2] using hτ 2
      have hs32 : s 2 = s 3 ^ 2 := by simpa [hp3] using hτ 3
      by_cases hs2_one : s 2 = 1
      · have hs3_one : s 3 = 1 := by rw [hs23, hs2_one, one_pow]
        exact Or.inl (eq_one_of_comp_eq_one hs0 hs1 hs2_one hs3_one)
      · have hp3' : s 2 ^ 3 = 1 := pow_pred_eq_one (by
          rw [show s 2 ^ 4 = (s 2 ^ 2) ^ 2 by group, ← hs23, ← hs32])
        refine Or.inr (Or.inl ⟨s 2, orderOf_eq_prime hp3' hs2_one, ?_⟩)
        rw [← map_univ_comp_perm t τ, map_univ_fin4_eq s, hs0, hs1, hs23]
    · set ρ13 : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
      have hτ := conj_rel ρ13 h13
      have hp0 : ρ13 0 = 0 := by decide
      have hp1 : ρ13 1 = 2 := by decide
      have hp2 : ρ13 2 = 3 := by decide
      have hp3 : ρ13 3 = 1 := by decide
      have hs0 : s 0 = 1 := sq_eq_self_imp_one (by simpa [hp0] using (hτ 0).symm)
      have hs2 : s 2 = s 1 ^ 2 := by simpa [hp1] using hτ 1
      have hs3 : s 3 = s 2 ^ 2 := by simpa [hp2] using hτ 2
      have hs1 : s 1 = s 3 ^ 2 := by simpa [hp3] using hτ 3
      by_cases hs1_one : s 1 = 1
      · have hs2_one : s 2 = 1 := by rw [hs2, hs1_one, one_pow]
        have hs3_one : s 3 = 1 := by rw [hs3, hs2_one, one_pow]
        exact Or.inl (eq_one_of_comp_eq_one hs0 hs1_one hs2_one hs3_one)
      · have hs3' : s 3 = s 1 ^ 4 := by rw [hs3, hs2]; group
        have hp7 : s 1 ^ 7 = 1 := pow_pred_eq_one (by
          rw [show s 1 ^ 8 = (s 1 ^ 4) ^ 2 by group, ← hs3', ← hs1])
        refine Or.inr (Or.inr (Or.inl ⟨s 1, orderOf_eq_prime hp7 hs1_one, ?_⟩))
        rw [← map_univ_comp_perm t τ, map_univ_fin4_eq s, hs0, hs2, hs3']
    · set ρ22 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
      have hτ := conj_rel ρ22 h22
      have hp0 : ρ22 0 = 1 := by decide
      have hp1 : ρ22 1 = 0 := by decide
      have hp2 : ρ22 2 = 3 := by decide
      have hp3 : ρ22 3 = 2 := by decide
      have hs01 : s 1 = s 0 ^ 2 := by simpa [hp0] using hτ 0
      have hs10 : s 0 = s 1 ^ 2 := by simpa [hp1] using hτ 1
      have hs23 : s 3 = s 2 ^ 2 := by simpa [hp2] using hτ 2
      have hs32 : s 2 = s 3 ^ 2 := by simpa [hp3] using hτ 3
      have hp3_0 : s 0 ^ 3 = 1 := pow_pred_eq_one (by
        rw [show s 0 ^ 4 = (s 0 ^ 2) ^ 2 by group, ← hs01, ← hs10])
      have hp3_2 : s 2 ^ 3 = 1 := pow_pred_eq_one (by
        rw [show s 2 ^ 4 = (s 2 ^ 2) ^ 2 by group, ← hs23, ← hs32])
      by_cases hs0_one : s 0 = 1
      · have hs1_one : s 1 = 1 := by rw [hs01, hs0_one, one_pow]
        by_cases hs2_one : s 2 = 1
        · have hs3_one : s 3 = 1 := by rw [hs23, hs2_one, one_pow]
          exact Or.inl (eq_one_of_comp_eq_one hs0_one hs1_one hs2_one hs3_one)
        · refine Or.inr (Or.inl ⟨s 2, orderOf_eq_prime hp3_2 hs2_one, ?_⟩)
          rw [← map_univ_comp_perm t τ, map_univ_fin4_eq s, hs0_one, hs1_one, hs23]
      · have hord0 : orderOf (s 0) = 3 := orderOf_eq_prime hp3_0 hs0_one
        by_cases hs2_one : s 2 = 1
        · refine Or.inr (Or.inl ⟨s 0, hord0, ?_⟩)
          rw [← map_univ_comp_perm t τ, map_univ_fin4_eq s, hs01, hs2_one,
            show s 3 = 1 by rw [hs23, hs2_one, one_pow]]
          exact ms4_swap_blocks (s 0) (s 0 ^ 2) 1 1
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨s 0, hord0, ?_⟩)))
          rcases cube_roots_dichotomy hord0 (orderOf_eq_prime hp3_2 hs2_one) with h20 | h20sq
          · rw [← map_univ_comp_perm t τ, map_univ_fin4_eq s, hs01, hs23, h20]
            exact ms4_swap12 (s 0) (s 0 ^ 2) (s 0) (s 0 ^ 2)
          · have hs3_eq : s 3 = s 0 := by
              rw [hs23, h20sq, show (s 0 ^ 2) ^ 2 = s 0 ^ 3 * s 0 by group, hp3_0, one_mul]
            rw [← map_univ_comp_perm t τ, map_univ_fin4_eq s, hs01, h20sq, hs3_eq]
            exact (ms4_swap23 (s 0) (s 0 ^ 2) (s 0 ^ 2) (s 0)).trans
              (ms4_swap12 (s 0) (s 0 ^ 2) (s 0) (s 0 ^ 2))
    · have hτ := conj_rel (finRotate 4) h4
      have hr0 : finRotate 4 0 = 1 := by decide
      have hr1 : finRotate 4 1 = 2 := by decide
      have hr2 : finRotate 4 2 = 3 := by decide
      have hr3 : finRotate 4 3 = 0 := by decide
      have hs1 : s 1 = s 0 ^ 2 := by simpa [hr0] using hτ 0
      have hs2 : s 2 = s 0 ^ 4 := by
        have h : s 2 = s 1 ^ 2 := by simpa [hr1] using hτ 1
        rw [h, hs1]; group
      have hs3 : s 3 = s 0 ^ 8 := by
        have h : s 3 = s 2 ^ 2 := by simpa [hr2] using hτ 2
        rw [h, hs2]; group
      have hs0 : s 0 = s 3 ^ 2 := by simpa [hr3] using hτ 3
      have hdvd15 : orderOf (s 0) ∣ 15 := orderOf_dvd_iff_pow_eq_one.mpr <| pow_pred_eq_one <| by
        rw [show s 0 ^ 16 = (s 0 ^ 8) ^ 2 by group, ← hs3, ← hs0]
      have hd_cases :
          orderOf (s 0) = 1 ∨ orderOf (s 0) = 3 ∨ orderOf (s 0) = 5 ∨ orderOf (s 0) = 15 := by
        have hle : orderOf (s 0) ≤ 15 := Nat.le_of_dvd (by omega) hdvd15
        have hpos : 0 < orderOf (s 0) := Nat.pos_of_dvd_of_pos hdvd15 (by omega)
        rcases hdvd15 with ⟨k, hk⟩; interval_cases d : orderOf (s 0) <;> omega
      rcases hd_cases with hd1 | hd3 | hd5 | hd15
      · have h0 := orderOf_eq_one_iff.mp hd1
        have h1' : s 1 = 1 := by rw [hs1, h0, one_pow]
        have h2' : s 2 = 1 := by rw [hs2, h0, one_pow]
        have h3' : s 3 = 1 := by rw [hs3, h0, one_pow]
        exact Or.inl (eq_one_of_comp_eq_one h0 h1' h2' h3')
      · have hp3 := pow_orderOf_eq_one hd3
        have hs2' : s 2 = s 0 := by
          rw [hs2, show s 0 ^ 4 = s 0 ^ 3 * s 0 by group, hp3, one_mul]
        have hs3' : s 3 = s 0 ^ 2 := by
          rw [hs3, show s 0 ^ 8 = (s 0 ^ 3) ^ 2 * s 0 ^ 2 by group, hp3]; group
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨s 0, hd3, ?_⟩)))
        rw [← map_univ_comp_perm t τ, map_univ_fin4_eq s, hs1, hs2', hs3']
        exact ms4_swap12 (s 0) (s 0 ^ 2) (s 0) (s 0 ^ 2)
      · have hp5 := pow_orderOf_eq_one hd5
        have hs3' : s 3 = s 0 ^ 3 := by
          rw [hs3, show s 0 ^ 8 = s 0 ^ 5 * s 0 ^ 3 by group, hp5, one_mul]
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s 0, hd5, ?_⟩))))
        rw [← map_univ_comp_perm t τ, map_univ_fin4_eq s, hs1, hs2, hs3']
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s 0, hd15, ?_⟩))))
        rw [← map_univ_comp_perm t τ, map_univ_fin4_eq s, hs1, hs2, hs3]
  · intro hcfg
    have sq_map : Finset.univ.val.map (fun j : Fin 4 ↦ t j ^ 2) =
        (Finset.univ.val.map t).map (fun x : Fˣ ↦ x ^ 2) := by rw [Multiset.map_map]; rfl
    have map4 : ∀ a b c d : Fˣ,
        ({a, b, c, d} : Multiset Fˣ).map (fun x : Fˣ ↦ x ^ 2) = {a ^ 2, b ^ 2, c ^ 2, d ^ 2} :=
      fun _ _ _ _ ↦ by simp [Multiset.insert_eq_cons]
    rw [sq_map]
    rcases hcfg with rfl | ⟨ω, hω, ht⟩ | ⟨ζ, hζ, ht⟩ | ⟨ω, hω, ht⟩ | ⟨ζ, hζ, ht⟩ | ⟨ζ, hζ, ht⟩
    · simp
    · rw [ht, map4, one_pow, show (ω ^ 2) ^ 2 = ω by
        rw [show (ω ^ 2) ^ 2 = ω ^ 3 * ω by group, pow_orderOf_eq_one hω, one_mul]]
      exact ms4_swap23 1 1 ω (ω ^ 2)
    · rw [ht, map4, one_pow, show (ζ ^ 2) ^ 2 = ζ ^ 4 by group, show (ζ ^ 4) ^ 2 = ζ by
        rw [show (ζ ^ 4) ^ 2 = ζ ^ 7 * ζ by group, pow_orderOf_eq_one hζ, one_mul]]
      exact ms4_rot3 1 ζ (ζ ^ 2) (ζ ^ 4)
    · rw [ht, map4, show (ω ^ 2) ^ 2 = ω by
        rw [show (ω ^ 2) ^ 2 = ω ^ 3 * ω by group, pow_orderOf_eq_one hω, one_mul]]
      exact ms4_swap_blocks ω ω (ω ^ 2) (ω ^ 2)
    · have h5 := pow_orderOf_eq_one hζ
      rw [ht, map4, show (ζ ^ 2) ^ 2 = ζ ^ 4 by group,
        show (ζ ^ 4) ^ 2 = ζ ^ 3 by rw [show (ζ ^ 4) ^ 2 = ζ ^ 5 * ζ ^ 3 by group, h5, one_mul],
        show (ζ ^ 3) ^ 2 = ζ by rw [show (ζ ^ 3) ^ 2 = ζ ^ 5 * ζ by group, h5, one_mul]]
      exact ms4_rot4 ζ (ζ ^ 2) (ζ ^ 4) (ζ ^ 3)
    · have h15 := pow_orderOf_eq_one hζ
      rw [ht, map4, show (ζ ^ 2) ^ 2 = ζ ^ 4 by group, show (ζ ^ 4) ^ 2 = ζ ^ 8 by group,
        show (ζ ^ 8) ^ 2 = ζ by rw [show (ζ ^ 8) ^ 2 = ζ ^ 15 * ζ by group, h15, one_mul]]
      exact ms4_rot4 ζ (ζ ^ 2) (ζ ^ 4) (ζ ^ 8)

end Classification

/-! ### 3. Fixed-point counts `b({1, 1, 1, 1}, t)` for each configuration -/

section FixedPointCounts

/-- For `t = 1`, `monomialElem (permOfPartition part1111) 1 = 1` fixes all of `GL_4(F)`, giving
`b({1, 1, 1, 1}, 1) = (q^4 - 1)(q^4 - q)(q^4 - q^2)(q^4 - q^3)`. -/
theorem fixedMatrixCount_part1111_one (F : Type u) [Field F] [Fintype F] :
    fixedMatrixCount F part1111 1 =
      (Fintype.card F ^ 4 - 1) * (Fintype.card F ^ 4 - Fintype.card F) *
        (Fintype.card F ^ 4 - Fintype.card F ^ 2) *
        (Fintype.card F ^ 4 - Fintype.card F ^ 3) := by
  rw [fixedMatrixCount_def, permOfPartition_part1111, monomialElem_one_one, MulOpposite.op_one]
  have hfix : MulAction.fixedBy (GL (Fin 4) F) (1 : (MonomialSemidirect 4 F)ᵐᵒᵖ) = Set.univ := by
    ext A; simp
  rw [hfix, Nat.card_congr (Equiv.Set.univ (GL (Fin 4) F)), Matrix.card_GL_field,
    Fin.prod_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]; rfl

/-- Factored polynomial form of `b({1, 1, 1, 1}, t)` for `IsConfig61a t`. -/
theorem fixedMatrixCount_of_isConfig61a {F : Type u} [Field F] [Fintype F]
    {t : Fin 4 → Fˣ} (ht : IsConfig61a t) :
    fixedMatrixCount F part1111 t =
      Fintype.card F ^ 6 * (Fintype.card F - 1) ^ 4 * (Fintype.card F + 1) ^ 2 *
        (Fintype.card F ^ 2 + 1) * (Fintype.card F ^ 2 + Fintype.card F + 1) := by
  rcases ht with rfl
  rw [fixedMatrixCount_part1111_one]
  set q : ℕ := Fintype.card F
  have hq : 1 ≤ q := Nat.le_of_lt Fintype.one_lt_card
  have h0 : 1 ≤ q ^ 4 := Nat.one_le_pow 4 q hq
  have h1 : q ≤ q ^ 4 := by simpa using Nat.pow_le_pow_right hq (show 1 ≤ 4 by omega)
  have h2 : q ^ 2 ≤ q ^ 4 := Nat.pow_le_pow_right hq (by omega)
  have h3 : q ^ 3 ≤ q ^ 4 := Nat.pow_le_pow_right hq (by omega)
  zify [hq, h0, h1, h2, h3]; ring

private lemma diagGL_mul_permGL_apply {F : Type u} [Field F]
    (u : Fin 4 → Fˣ) (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    (diagGL 4 F u * permGL 4 F π⁻¹).val i j = if i = π.symm j then (u i : F) else 0 := by
  simp only [Units.val_mul, diagGL_val, permGL_val, Matrix.mul_apply, diagMatrixOfUnits_apply,
    permMatrix_apply, Equiv.Perm.inv_def]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Ne.symm hki]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma fixedMatrixCount_part1111_of_nodup {F : Type u} [Field F] [Fintype F]
    {t : Fin 4 → Fˣ} (hnodup : (Finset.univ.val.map t).Nodup)
    (hmap : Finset.univ.val.map t = Finset.univ.val.map fun j : Fin 4 ↦ t j ^ 2) :
    fixedMatrixCount F part1111 t = (Fintype.card F - 1) ^ 4 := by
  classical
  have hinj : Function.Injective t := by
    intro i j hij; by_contra hne
    have huniv : (Finset.univ : Finset (Fin 4)).val = {0, 1, 2, 3} := by decide
    rw [huniv] at hnodup
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton, not_or] at hnodup
    fin_cases i <;> fin_cases j <;> simp_all
  rcases exists_perm_of_map_univ_eq (fun j ↦ t j ^ 2) t hmap.symm with ⟨π, hπ⟩
  have hπ' : ∀ i : Fin 4, t i = t (π i) ^ 2 := fun i ↦ (hπ i).symm
  let f : (Fin 4 → Fˣ) →
      MulAction.fixedBy (GL (Fin 4) F)
        (MulOpposite.op (monomialElem (permOfPartition part1111) t)) :=
    fun u ↦ ⟨diagGL 4 F u * permGL 4 F π⁻¹, by
      rw [mem_fixedBy_part1111_iff_support]
      intro i j hij
      rw [diagGL_mul_permGL_apply] at hij
      by_cases h : i = π.symm j
      · have hj : j = π i := by rw [h]; exact (Equiv.apply_symm_apply π j).symm
        subst hj; exact hπ' i
      · simp [h] at hij⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun u₁ u₂ hu ↦ funext fun i ↦ Units.ext ?_, fun A ↦ ?_⟩
    · have h := congrFun (congrFun (congrArg (fun X ↦ X.1.val) hu) i) (π i)
      dsimp only [f] at h
      rw [diagGL_mul_permGL_apply, diagGL_mul_permGL_apply] at h
      simpa using h
    · have hA := (mem_fixedBy_part1111_iff_support t A.1).mp A.2
      have hzero : ∀ i j : Fin 4, j ≠ π i → A.1.val i j = 0 := fun i j hj ↦ by
        by_contra hnz
        have hij' : π⁻¹ j = i := hinj <| by
          calc t (π⁻¹ j) = t (π (π⁻¹ j)) ^ 2 := hπ' (π⁻¹ j)
            _ = t j ^ 2 := by simp
            _ = t i := (hA i j hnz).symm
        exact hj (by simpa using congrArg (⇑π) hij')
      have hnz : ∀ i : Fin 4, A.1.val i (π i) ≠ 0 := fun i h0 ↦ by
        have h1 : (A.1.val * A.1.inv) i i = 0 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hj : j = π i
          · subst hj; simp [h0]
          · simp [hzero i j hj]
        rw [A.1.val_inv, Matrix.one_apply_eq] at h1
        exact one_ne_zero h1
      refine ⟨fun i ↦ Units.mk0 (A.1.val i (π i)) (hnz i), ?_⟩
      apply Subtype.ext; apply Units.ext; ext i j
      dsimp only [f]
      rw [diagGL_mul_permGL_apply]
      by_cases hj : j = π i
      · subst hj; simp
      · have hne : i ≠ π.symm j := fun h ↦ hj (by rw [h]; exact (Equiv.apply_symm_apply π j).symm)
        simp [hne, hzero i j hj]
  rw [fixedMatrixCount_def, ← Nat.card_congr (Equiv.ofBijective f hbij)]
  simp [Nat.card_eq_fintype_card, Fintype.card_units]

private lemma nodup4_of_pow_lt {G : Type*} [Group G] {ζ : G} {d a b c e : ℕ}
    (hζ : orderOf ζ = d) (ha : a < d) (hb : b < d) (hc : c < d) (he : e < d)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) :
    ({ζ ^ a, ζ ^ b, ζ ^ c, ζ ^ e} : Multiset G).Nodup := by
  simp [Multiset.insert_eq_cons, pow_ne_of_ne_lt hζ ha hb hab, pow_ne_of_ne_lt hζ ha hc hac,
    pow_ne_of_ne_lt hζ ha he hae, pow_ne_of_ne_lt hζ hb hc hbc, pow_ne_of_ne_lt hζ hb he hbe,
    pow_ne_of_ne_lt hζ hc he hce]

/-- Fixed-point count `b({1, 1, 1, 1}, t) = (q - 1)^4` for a primitive `7`-th root configuration
`IsConfig61c1 t`. -/
theorem fixedMatrixCount_of_isConfig61c1 {F : Type u} [Field F] [Fintype F]
    {t : Fin 4 → Fˣ} (ht : IsConfig61c1 t) :
    fixedMatrixCount F part1111 t = (Fintype.card F - 1) ^ 4 := by
  have hmap := (map_univ_eq_sq_iff t).mpr (Or.inr (Or.inr (Or.inl ht)))
  rcases ht with ⟨ζ, hζ, hm⟩
  refine fixedMatrixCount_part1111_of_nodup (hm ▸ ?_) hmap
  simpa using nodup4_of_pow_lt hζ (a := 0) (b := 1) (c := 2) (e := 4) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Fixed-point count `b({1, 1, 1, 1}, t) = (q - 1)^4` for a primitive `5`-th root configuration
`IsConfig61d12 t`. -/
theorem fixedMatrixCount_of_isConfig61d12 {F : Type u} [Field F] [Fintype F]
    {t : Fin 4 → Fˣ} (ht : IsConfig61d12 t) :
    fixedMatrixCount F part1111 t = (Fintype.card F - 1) ^ 4 := by
  have hmap := (map_univ_eq_sq_iff t).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht)))))
  rcases ht with ⟨ζ, hζ, hm⟩
  refine fixedMatrixCount_part1111_of_nodup (hm ▸ ?_) hmap
  simpa using nodup4_of_pow_lt hζ (a := 1) (b := 2) (c := 4) (e := 3) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Fixed-point count `b({1, 1, 1, 1}, t) = (q - 1)^4` for a primitive `15`-th root configuration
`IsConfig61d13 t`. -/
theorem fixedMatrixCount_of_isConfig61d13 {F : Type u} [Field F] [Fintype F]
    {t : Fin 4 → Fˣ} (ht : IsConfig61d13 t) :
    fixedMatrixCount F part1111 t = (Fintype.card F - 1) ^ 4 := by
  have hmap := (map_univ_eq_sq_iff t).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ht)))))
  rcases ht with ⟨ζ, hζ, hm⟩
  refine fixedMatrixCount_part1111_of_nodup (hm ▸ ?_) hmap
  simpa using nodup4_of_pow_lt hζ (a := 1) (b := 2) (c := 4) (e := 8) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private def mkGL2 {F : Type u} [Field F] (M N : Matrix (Fin 2) (Fin 2) F)
    (h : ∀ i j : Fin 2, M i 0 * N 0 j + M i 1 * N 1 j = if i = j then 1 else 0) :
    GL (Fin 2) F :=
  have hMN : M * N = 1 := by
    ext i j; simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] using h i j
  ⟨M, N, hMN, mul_eq_one_comm.mp hMN⟩

private def blockMat4 {F : Type u} [Field F] (M₁ M₂ : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 4) (Fin 4) F :=
  Matrix.of ![![M₁ 0 0, M₁ 0 1, 0, 0], ![M₁ 1 0, M₁ 1 1, 0, 0],
              ![0, 0, M₂ 0 0, M₂ 0 1], ![0, 0, M₂ 1 0, M₂ 1 1]]

private def antiBlockMat4 {F : Type u} [Field F] (M₁ M₂ : Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 4) (Fin 4) F :=
  Matrix.of ![![0, 0, M₁ 0 0, M₁ 0 1], ![0, 0, M₁ 1 0, M₁ 1 1],
              ![M₂ 0 0, M₂ 0 1, 0, 0], ![M₂ 1 0, M₂ 1 1, 0, 0]]

private lemma blockMat4_mul_one {F : Type u} [Field F] {M₁ N₁ M₂ N₂ : Matrix (Fin 2) (Fin 2) F}
    (h1 : M₁ * N₁ = 1) (h2 : M₂ * N₂ = 1) : blockMat4 M₁ M₂ * blockMat4 N₁ N₂ = 1 := by
  have e1 : ∀ r c : Fin 2, M₁ r 0 * N₁ 0 c + M₁ r 1 * N₁ 1 c =
      (1 : Matrix (Fin 2) (Fin 2) F) r c := fun r c ↦ by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h1 r) c
  have e2 : ∀ r c : Fin 2, M₂ r 0 * N₂ 0 c + M₂ r 1 * N₂ 1 c =
      (1 : Matrix (Fin 2) (Fin 2) F) r c := fun r c ↦ by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h2 r) c
  ext r c; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases r <;> fin_cases c <;>
    simp [blockMat4, e1 0 0, e1 0 1, e1 1 0, e1 1 1, e2 0 0, e2 0 1, e2 1 0, e2 1 1]

private lemma antiBlockMat4_mul_one {F : Type u} [Field F]
    {M₁ N₁ M₂ N₂ : Matrix (Fin 2) (Fin 2) F}
    (h1 : M₁ * N₁ = 1) (h2 : M₂ * N₂ = 1) : antiBlockMat4 M₁ M₂ * antiBlockMat4 N₂ N₁ = 1 := by
  have e1 : ∀ r c : Fin 2, M₁ r 0 * N₁ 0 c + M₁ r 1 * N₁ 1 c =
      (1 : Matrix (Fin 2) (Fin 2) F) r c := fun r c ↦ by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h1 r) c
  have e2 : ∀ r c : Fin 2, M₂ r 0 * N₂ 0 c + M₂ r 1 * N₂ 1 c =
      (1 : Matrix (Fin 2) (Fin 2) F) r c := fun r c ↦ by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h2 r) c
  ext r c; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases r <;> fin_cases c <;>
    simp [antiBlockMat4, e1 0 0, e1 0 1, e1 1 0, e1 1 1, e2 0 0, e2 0 1, e2 1 0, e2 1 1]

private def blockGL4 {F : Type u} [Field F] (B₁ B₂ : GL (Fin 2) F) : GL (Fin 4) F :=
  ⟨blockMat4 B₁.val B₂.val, blockMat4 B₁.inv B₂.inv,
    blockMat4_mul_one B₁.val_inv B₂.val_inv, blockMat4_mul_one B₁.inv_val B₂.inv_val⟩

private def antiBlockGL4 {F : Type u} [Field F] (B₁ B₂ : GL (Fin 2) F) : GL (Fin 4) F :=
  ⟨antiBlockMat4 B₁.val B₂.val, antiBlockMat4 B₂.inv B₁.inv,
    antiBlockMat4_mul_one B₁.val_inv B₂.val_inv, antiBlockMat4_mul_one B₂.inv_val B₁.inv_val⟩

private def antiDiag2GL {F : Type u} [Field F] (u v : Fˣ) : GL (Fin 2) F :=
  mkGL2 (Matrix.of ![![0, (u : F)], ![(v : F), 0]])
    (Matrix.of ![![0, ((v⁻¹ : Fˣ) : F)], ![((u⁻¹ : Fˣ) : F), 0]])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)

/-- Fixed-point count `b({1, 1, 1, 1}, t) = q (q - 1)^4 (q + 1)` for a mixed identity and
cube-root configuration `IsConfig61b t`. -/
theorem fixedMatrixCount_of_isConfig61b {F : Type u} [Field F] [Fintype F]
    {t : Fin 4 → Fˣ} (ht : IsConfig61b t) :
    fixedMatrixCount F part1111 t =
      Fintype.card F * (Fintype.card F - 1) ^ 4 * (Fintype.card F + 1) := by
  classical
  rcases ht with ⟨ω, hω, hm⟩
  have hω4 : (ω ^ 2) ^ 2 = ω := by
    rw [show (ω ^ 2) ^ 2 = ω ^ 3 * ω by group, pow_orderOf_eq_one hω, one_mul]
  have hω1 : ω ≠ 1 := by
    simpa using pow_ne_of_ne_lt hω (a := 1) (b := 0) (by omega) (by omega) (by omega)
  have hω21 : ω ^ 2 ≠ 1 := by
    simpa using pow_ne_of_ne_lt hω (a := 2) (b := 0) (by omega) (by omega) (by omega)
  have hω2ω : ω ^ 2 ≠ ω := by
    simpa using pow_ne_of_ne_lt hω (a := 2) (b := 1) (by omega) (by omega) (by omega)
  have hm0 : Finset.univ.val.map ![1, 1, ω, ω ^ 2] = {1, 1, ω, ω ^ 2} := by
    rw [map_univ_fin4_eq]; rfl
  rcases exists_perm_of_map_univ_eq t ![1, 1, ω, ω ^ 2] (hm.trans hm0.symm) with ⟨τ, hτ⟩
  let f : GL (Fin 2) F × Fˣ × Fˣ →
      MulAction.fixedBy (GL (Fin 4) F)
        (MulOpposite.op (monomialElem (permOfPartition part1111) ![1, 1, ω, ω ^ 2])) :=
    fun p ↦ ⟨blockGL4 p.1 (antiDiag2GL p.2.1 p.2.2), by
      rw [mem_fixedBy_part1111_iff_support]
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [blockGL4, blockMat4, antiDiag2GL, mkGL2, hω4] at hij ⊢⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨B₁, u₁, v₁⟩ ⟨B₂, u₂, v₂⟩ h ↦ ?_, fun A ↦ ?_⟩
    · have hv := congrArg (fun X ↦ X.1.val) h
      have hB : B₁ = B₂ := by
        ext r c
        have hrc := congrFun (congrFun hv (Fin.castLE (by omega) r)) (Fin.castLE (by omega) c)
        fin_cases r <;> fin_cases c <;> simpa [f, blockGL4, blockMat4] using hrc
      have hu : u₁ = u₂ := Units.ext (by
        simpa [f, blockGL4, blockMat4, antiDiag2GL, mkGL2] using congrFun (congrFun hv 2) 3)
      have hv' : v₁ = v₂ := Units.ext (by
        simpa [f, blockGL4, blockMat4, antiDiag2GL, mkGL2] using congrFun (congrFun hv 3) 2)
      simp [hB, hu, hv']
    · have hs := (mem_fixedBy_part1111_iff_support ![1, 1, ω, ω ^ 2] A.1).mp A.2
      have h02 : A.1.val 0 2 = 0 := by by_contra h; exact hω21 (by simpa using (hs 0 2 h).symm)
      have h03 : A.1.val 0 3 = 0 := by
        by_contra h; exact hω1 (by simpa [hω4] using (hs 0 3 h).symm)
      have h12 : A.1.val 1 2 = 0 := by by_contra h; exact hω21 (by simpa using (hs 1 2 h).symm)
      have h13 : A.1.val 1 3 = 0 := by
        by_contra h; exact hω1 (by simpa [hω4] using (hs 1 3 h).symm)
      have h20 : A.1.val 2 0 = 0 := by by_contra h; exact hω1 (by simpa using hs 2 0 h)
      have h21 : A.1.val 2 1 = 0 := by by_contra h; exact hω1 (by simpa using hs 2 1 h)
      have h22 : A.1.val 2 2 = 0 := by by_contra h; exact hω2ω (by simpa using (hs 2 2 h).symm)
      have h30 : A.1.val 3 0 = 0 := by by_contra h; exact hω21 (by simpa using hs 3 0 h)
      have h31 : A.1.val 3 1 = 0 := by by_contra h; exact hω21 (by simpa using hs 3 1 h)
      have h33 : A.1.val 3 3 = 0 := by by_contra h; exact hω2ω (by simpa [hω4] using hs 3 3 h)
      let top : Fin 2 → Fin 4 := ![0, 1]
      let B : GL (Fin 2) F := mkGL2 (fun i j ↦ A.1.val (top i) (top j))
        (fun i j ↦ A.1.inv (top i) (top j)) fun i j ↦ by
          have hrc := congrFun (congrFun A.1.val_inv (top i)) (top j)
          rw [Matrix.mul_apply, Fin.sum_univ_four] at hrc
          fin_cases i <;> fin_cases j <;>
            simpa [top, h02, h03, h12, h13, Matrix.one_apply] using hrc
      have hu : A.1.val 2 3 ≠ 0 := fun h0 ↦ by
        have hrow := congrFun (congrFun A.1.val_inv 2) 2
        rw [Matrix.mul_apply, Fin.sum_univ_four] at hrow
        simp [h20, h21, h22, h0] at hrow
      have hv : A.1.val 3 2 ≠ 0 := fun h0 ↦ by
        have hrow := congrFun (congrFun A.1.val_inv 3) 3
        rw [Matrix.mul_apply, Fin.sum_univ_four] at hrow
        simp [h30, h31, h33, h0] at hrow
      refine ⟨(B, Units.mk0 (A.1.val 2 3) hu, Units.mk0 (A.1.val 3 2) hv), ?_⟩
      apply Subtype.ext; apply Units.ext
      change blockMat4 (fun r c ↦ A.1.val (top r) (top c))
        (Matrix.of ![![0, A.1.val 2 3], ![A.1.val 3 2, 0]]) = A.1.val
      clear f B; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [top, blockMat4, h02, h03, h12, h13, h20, h21, h22, h30, h31, h33]
  rw [← fixedMatrixCount_part1111_comp_perm t τ, show t ∘ τ = ![1, 1, ω, ω ^ 2] from funext hτ,
    fixedMatrixCount_def, ← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod,
    Nat.card_prod, Matrix.card_GL_field, Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, Nat.card_eq_fintype_card,
    Fintype.card_units]
  set q : ℕ := Fintype.card F
  have hq : 1 ≤ q := Nat.le_of_lt Fintype.one_lt_card
  zify [hq, Nat.one_le_pow 2 q hq,
    show q ≤ q ^ 2 by simpa using Nat.pow_le_pow_right hq (show 1 ≤ 2 by omega)]
  ring

/-- Fixed-point count `b({1, 1, 1, 1}, t) = (q - 1)^4 q^2 (q + 1)^2` for a paired primitive
cube-root configuration `IsConfig61d11 t`. -/
theorem fixedMatrixCount_of_isConfig61d11 {F : Type u} [Field F] [Fintype F]
    {t : Fin 4 → Fˣ} (ht : IsConfig61d11 t) :
    fixedMatrixCount F part1111 t =
      (Fintype.card F - 1) ^ 4 * Fintype.card F ^ 2 * (Fintype.card F + 1) ^ 2 := by
  classical
  rcases ht with ⟨ω, hω, hm⟩
  have hω4 : (ω ^ 2) ^ 2 = ω := by
    rw [show (ω ^ 2) ^ 2 = ω ^ 3 * ω by group, pow_orderOf_eq_one hω, one_mul]
  have hω2ω : ω ^ 2 ≠ ω := by
    simpa using pow_ne_of_ne_lt hω (a := 2) (b := 1) (by omega) (by omega) (by omega)
  have hm0 : Finset.univ.val.map ![ω, ω, ω ^ 2, ω ^ 2] = {ω, ω, ω ^ 2, ω ^ 2} := by
    rw [map_univ_fin4_eq]; rfl
  rcases exists_perm_of_map_univ_eq t ![ω, ω, ω ^ 2, ω ^ 2] (hm.trans hm0.symm) with ⟨τ, hτ⟩
  let f : GL (Fin 2) F × GL (Fin 2) F →
      MulAction.fixedBy (GL (Fin 4) F)
        (MulOpposite.op (monomialElem (permOfPartition part1111) ![ω, ω, ω ^ 2, ω ^ 2])) :=
    fun p ↦ ⟨antiBlockGL4 p.1 p.2, by
      rw [mem_fixedBy_part1111_iff_support]
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [antiBlockGL4, antiBlockMat4, hω4] at hij ⊢⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun ⟨B₁, C₁⟩ ⟨B₂, C₂⟩ h ↦ ?_, fun A ↦ ?_⟩
    · have hv := congrArg (fun X ↦ X.1.val) h
      let top : Fin 2 → Fin 4 := ![0, 1]
      let bot : Fin 2 → Fin 4 := ![2, 3]
      have hB : B₁ = B₂ := by
        ext r c
        have hrc := congrFun (congrFun hv (top r)) (bot c)
        fin_cases r <;> fin_cases c <;> simpa [f, top, bot, antiBlockGL4, antiBlockMat4] using hrc
      have hC : C₁ = C₂ := by
        ext r c
        have hrc := congrFun (congrFun hv (bot r)) (top c)
        fin_cases r <;> fin_cases c <;> simpa [f, top, bot, antiBlockGL4, antiBlockMat4] using hrc
      simp [hB, hC]
    · have hs := (mem_fixedBy_part1111_iff_support ![ω, ω, ω ^ 2, ω ^ 2] A.1).mp A.2
      have h00 : A.1.val 0 0 = 0 := by by_contra h; exact hω2ω (by simpa using (hs 0 0 h).symm)
      have h01 : A.1.val 0 1 = 0 := by by_contra h; exact hω2ω (by simpa using (hs 0 1 h).symm)
      have h10 : A.1.val 1 0 = 0 := by by_contra h; exact hω2ω (by simpa using (hs 1 0 h).symm)
      have h11 : A.1.val 1 1 = 0 := by by_contra h; exact hω2ω (by simpa using (hs 1 1 h).symm)
      have h22 : A.1.val 2 2 = 0 := by by_contra h; exact hω2ω (by simpa [hω4] using hs 2 2 h)
      have h23 : A.1.val 2 3 = 0 := by by_contra h; exact hω2ω (by simpa [hω4] using hs 2 3 h)
      have h32 : A.1.val 3 2 = 0 := by by_contra h; exact hω2ω (by simpa [hω4] using hs 3 2 h)
      have h33 : A.1.val 3 3 = 0 := by by_contra h; exact hω2ω (by simpa [hω4] using hs 3 3 h)
      let top : Fin 2 → Fin 4 := ![0, 1]
      let bot : Fin 2 → Fin 4 := ![2, 3]
      let B₁ : GL (Fin 2) F := mkGL2 (fun i j ↦ A.1.val (top i) (bot j))
        (fun i j ↦ A.1.inv (bot i) (top j)) fun i j ↦ by
          have hrc := congrFun (congrFun A.1.val_inv (top i)) (top j)
          rw [Matrix.mul_apply, Fin.sum_univ_four] at hrc
          fin_cases i <;> fin_cases j <;>
            simpa [top, bot, h00, h01, h10, h11, Matrix.one_apply] using hrc
      let B₂ : GL (Fin 2) F := mkGL2 (fun i j ↦ A.1.val (bot i) (top j))
        (fun i j ↦ A.1.inv (top i) (bot j)) fun i j ↦ by
          have hrc := congrFun (congrFun A.1.val_inv (bot i)) (bot j)
          rw [Matrix.mul_apply, Fin.sum_univ_four] at hrc
          fin_cases i <;> fin_cases j <;>
            simpa [top, bot, h22, h23, h32, h33, Matrix.one_apply] using hrc
      refine ⟨(B₁, B₂), ?_⟩
      apply Subtype.ext; apply Units.ext
      change antiBlockMat4 (fun r c ↦ A.1.val (top r) (bot c))
        (fun r c ↦ A.1.val (bot r) (top c)) = A.1.val
      clear f B₁ B₂; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [top, bot, antiBlockMat4, h00, h01, h10, h11, h22, h23, h32, h33]
  have hcomp : t ∘ τ = ![ω, ω, ω ^ 2, ω ^ 2] := funext hτ
  rw [← fixedMatrixCount_part1111_comp_perm t τ, hcomp, fixedMatrixCount_def,
    ← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, Matrix.card_GL_field,
    Fin.prod_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  set q : ℕ := Fintype.card F
  have hq : 1 ≤ q := Nat.le_of_lt Fintype.one_lt_card
  zify [hq, Nat.one_le_pow 2 q hq,
    show q ≤ q ^ 2 by simpa using Nat.pow_le_pow_right hq (show 1 ≤ 2 by omega)]
  ring

end FixedPointCounts

/-! ### 4. Tuple multiplicities and Burnside contribution `B({1, 1, 1, 1})` -/

section TupleCountsAndContribution

private lemma card_orderOf_units_eq {F : Type u} [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    ((Finset.univ : Finset Fˣ).filter fun x : Fˣ ↦ orderOf x = d).card =
      if d ∣ Fintype.card F - 1 then Nat.totient d else 0 := by
  by_cases hd : d ∣ Fintype.card F - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hd).elim]
    exact IsCyclic.card_orderOf_eq_totient (by simpa [Fintype.card_units] using hd)
  · rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ hord ↦ hd ?_)
    have hdvd : orderOf x ∣ Fintype.card F - 1 := by
      simpa [Fintype.card_units] using (orderOf_dvd_card (x := x))
    rwa [hord] at hdvd

/-- Exactly `1` tuple `t ∈ T_4` satisfies `IsConfig61a`. -/
theorem card_filter_isConfig61a (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    [DecidablePred (IsConfig61a (F := F))] :
    ((Finset.univ : Finset (Fin 4 → Fˣ)).filter IsConfig61a).card = 1 := by
  have heq : (Finset.univ : Finset (Fin 4 → Fˣ)).filter IsConfig61a = {1} := by
    ext t; simp [IsConfig61a]
  rw [heq, Finset.card_singleton]

private lemma card_filter_map_eq_of_inj {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} {g : Fin k → Fˣ} (hg : Function.Injective g) (m : Multiset (Fin k))
    {P : (Fin 4 → Fˣ) → Prop} [DecidablePred P]
    (hP : ∀ t : Fin 4 → Fˣ, P t ↔ Finset.univ.val.map t = m.map g) :
    ((Finset.univ : Finset (Fin 4 → Fˣ)).filter P).card =
      ((Finset.univ : Finset (Fin 4 → Fin k)).filter fun s ↦ Finset.univ.val.map s = m).card := by
  symm
  refine Finset.card_bij (fun s _ ↦ g ∘ s) (fun s hs ↦ ?_) (fun _ _ _ _ h ↦ funext fun i ↦ hg
    (congrFun h i)) (fun t ht ↦ ?_)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP _).mpr ?_⟩
    rw [← Multiset.map_map, (Finset.mem_filter.mp hs).2]
  · have hm : Finset.univ.val.map t = m.map g := (hP t).mp (Finset.mem_filter.mp ht).2
    have hex : ∀ i : Fin 4, ∃ j : Fin k, g j = t i := fun i ↦ by
      have hmem : t i ∈ m.map g := hm ▸ Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rcases Multiset.mem_map.mp hmem with ⟨j, _, hj⟩; exact ⟨j, hj⟩
    let s : Fin 4 → Fin k := fun i ↦ Classical.choose (hex i)
    have hgs : g ∘ s = t := funext fun i ↦ Classical.choose_spec (hex i)
    refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Multiset.map_injective hg ?_⟩, hgs⟩
    rw [Multiset.map_map, hgs, hm]

/-- Number of tuples `t ∈ T_4` satisfying `IsConfig61b`: `12` if `3 ∣ q - 1`, and `0`
otherwise. -/
theorem card_filter_isConfig61b (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    [DecidablePred (IsConfig61b (F := F))] :
    ((Finset.univ : Finset (Fin 4 → Fˣ)).filter IsConfig61b).card =
      if 3 ∣ Fintype.card F - 1 then 12 else 0 := by
  by_cases h3 : 3 ∣ Fintype.card F - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h h3).elim]
    have hpos : 0 < ((Finset.univ : Finset Fˣ).filter fun x : Fˣ ↦ orderOf x = 3).card := by
      rw [card_orderOf_units_eq, ite_eq_left_iff.mpr fun h ↦ (h h3).elim]; decide
    rcases Finset.card_pos.mp hpos with ⟨ω, hωf⟩
    have hω : orderOf ω = 3 := (Finset.mem_filter.mp hωf).2
    have hω4 : (ω ^ 2) ^ 2 = ω := by
      rw [show (ω ^ 2) ^ 2 = ω ^ 3 * ω by group, pow_orderOf_eq_one hω, one_mul]
    have hg : Function.Injective (![1, ω, ω ^ 2] : Fin 3 → Fˣ) := by
      have h01 : (1 : Fˣ) ≠ ω := by
        simpa using pow_ne_of_ne_lt hω (a := 0) (b := 1) (by omega) (by omega) (by omega)
      have h02 : (1 : Fˣ) ≠ ω ^ 2 := by
        simpa using pow_ne_of_ne_lt hω (a := 0) (b := 2) (by omega) (by omega) (by omega)
      have h12 : ω ≠ ω ^ 2 := by
        simpa using pow_ne_of_ne_lt hω (a := 1) (b := 2) (by omega) (by omega) (by omega)
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    rw [card_filter_map_eq_of_inj hg ({0, 0, 1, 2} : Multiset (Fin 3)) fun t ↦ ?_]
    · decide
    · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      refine ⟨fun ⟨ω', hω', hm'⟩ ↦ ?_,
        fun hm ↦ ⟨ω, hω, by simpa [Multiset.insert_eq_cons] using hm⟩⟩
      rcases cube_roots_dichotomy hω hω' with rfl | rfl
      · simpa [Multiset.insert_eq_cons] using hm'
      · rw [hm', hω4]; simpa [Multiset.insert_eq_cons] using ms4_swap23 1 1 (ω ^ 2) ω
  · rw [ite_eq_right_iff.mpr fun h ↦ (h3 h).elim]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ ⟨ω, hω, _⟩ ↦ h3 ?_)
    have hd : orderOf ω ∣ Fintype.card F - 1 := by
      simpa [Fintype.card_units] using (orderOf_dvd_card (x := ω))
    rwa [hω] at hd

/-- Number of tuples `t ∈ T_4` satisfying `IsConfig61d11`: `6` if `3 ∣ q - 1`, and `0`
otherwise. -/
theorem card_filter_isConfig61d11 (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    [DecidablePred (IsConfig61d11 (F := F))] :
    ((Finset.univ : Finset (Fin 4 → Fˣ)).filter IsConfig61d11).card =
      if 3 ∣ Fintype.card F - 1 then 6 else 0 := by
  by_cases h3 : 3 ∣ Fintype.card F - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h h3).elim]
    have hpos : 0 < ((Finset.univ : Finset Fˣ).filter fun x : Fˣ ↦ orderOf x = 3).card := by
      rw [card_orderOf_units_eq, ite_eq_left_iff.mpr fun h ↦ (h h3).elim]; decide
    rcases Finset.card_pos.mp hpos with ⟨ω, hωf⟩
    have hω : orderOf ω = 3 := (Finset.mem_filter.mp hωf).2
    have hω4 : (ω ^ 2) ^ 2 = ω := by
      rw [show (ω ^ 2) ^ 2 = ω ^ 3 * ω by group, pow_orderOf_eq_one hω, one_mul]
    have hg : Function.Injective (![ω, ω ^ 2] : Fin 2 → Fˣ) := by
      have h12 : ω ≠ ω ^ 2 := by
        simpa using pow_ne_of_ne_lt hω (a := 1) (b := 2) (by omega) (by omega) (by omega)
      intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    rw [card_filter_map_eq_of_inj hg ({0, 0, 1, 1} : Multiset (Fin 2)) fun t ↦ ?_]
    · decide
    · simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      refine ⟨fun ⟨ω', hω', hm'⟩ ↦ ?_,
        fun hm ↦ ⟨ω, hω, by simpa [Multiset.insert_eq_cons] using hm⟩⟩
      rcases cube_roots_dichotomy hω hω' with rfl | rfl
      · simpa [Multiset.insert_eq_cons] using hm'
      · rw [hm', hω4]; simpa [Multiset.insert_eq_cons] using ms4_swap_blocks (ω ^ 2) (ω ^ 2) ω ω
  · rw [ite_eq_right_iff.mpr fun h ↦ (h3 h).elim]
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun t _ ⟨ω, hω, _⟩ ↦ h3 ?_)
    have hd : orderOf ω ∣ Fintype.card F - 1 := by
      simpa [Fintype.card_units] using (orderOf_dvd_card (x := ω))
    rwa [hω] at hd

private lemma map_insertNth_fin4 {α : Type*} (i₀ : Fin 4) (a : α) (tail : Fin 3 → α) :
    Finset.univ.val.map (Fin.insertNth i₀ a tail) = {a, tail 0, tail 1, tail 2} := by
  rw [map_univ_fin4_eq]
  fin_cases i₀
  · rfl
  · exact ms4_swap01 (tail 0) a (tail 1) (tail 2)
  · exact (ms4_swap12 (tail 0) (tail 1) a (tail 2)).trans
      (ms4_swap01 (tail 0) a (tail 1) (tail 2))
  · exact ((ms4_swap23 (tail 0) (tail 1) (tail 2) a).trans
      (ms4_swap12 (tail 0) (tail 1) a (tail 2))).trans (ms4_swap01 (tail 0) a (tail 1) (tail 2))

/-- Number of tuples `t ∈ T_4` satisfying `IsConfig61c1`: `48` if `7 ∣ q - 1`, and `0`
otherwise. -/
theorem card_filter_isConfig61c1 (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    [DecidablePred (IsConfig61c1 (F := F))] :
    ((Finset.univ : Finset (Fin 4 → Fˣ)).filter IsConfig61c1).card =
      if 7 ∣ Fintype.card F - 1 then 48 else 0 := by
  let R7 : Finset Fˣ := Finset.univ.filter fun ζ : Fˣ ↦ orderOf ζ = 7
  let S : Finset (Fin 4 × Bool × Fˣ) := Finset.univ ×ˢ (Finset.univ ×ˢ R7)
  let mk : Fin 4 × Bool × Fˣ → Fin 4 → Fˣ := fun p ↦
    Fin.insertNth p.1 1 (if p.2.1 then ![p.2.2, p.2.2 ^ 4, p.2.2 ^ 2]
      else ![p.2.2, p.2.2 ^ 2, p.2.2 ^ 4])
  have hcard : S.card = ((Finset.univ : Finset (Fin 4 → Fˣ)).filter IsConfig61c1).card := by
    refine Finset.card_bij (fun p _ ↦ mk p) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ _ heq ↦ ?_)
      (fun t ht ↦ ?_)
    · rcases p with ⟨i₀, b, ζ⟩
      have hζ : orderOf ζ = 7 := (Finset.mem_filter.mp (Finset.mem_product.mp
        (Finset.mem_product.mp hp).2).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ζ, hζ, ?_⟩
      dsimp only [mk]; rw [map_insertNth_fin4]
      cases b
      · rfl
      · exact ms4_swap23 1 ζ (ζ ^ 4) (ζ ^ 2)
    · rcases p₁ with ⟨i₁, b₁, ζ₁⟩; rcases p₂ with ⟨i₂, b₂, ζ₂⟩
      have hζ₁ : orderOf ζ₁ = 7 := (Finset.mem_filter.mp (Finset.mem_product.mp
        (Finset.mem_product.mp hp₁).2).2).2
      have h10 : ζ₁ ≠ 1 := by
        simpa using pow_ne_of_ne_lt hζ₁ (a := 1) (b := 0) (by omega) (by omega) (by omega)
      have h20 : ζ₁ ^ 2 ≠ 1 := by
        simpa using pow_ne_of_ne_lt hζ₁ (a := 2) (b := 0) (by omega) (by omega) (by omega)
      have h40 : ζ₁ ^ 4 ≠ 1 := by
        simpa using pow_ne_of_ne_lt hζ₁ (a := 4) (b := 0) (by omega) (by omega) (by omega)
      have h24 : ζ₁ ^ 2 ≠ ζ₁ ^ 4 := pow_ne_of_ne_lt hζ₁ (by omega) (by omega) (by omega)
      have hi : i₁ = i₂ := by
        have hval := congrFun heq i₂
        have hmk2 : mk (i₂, b₂, ζ₂) i₂ = 1 := by simp [mk]
        rw [hmk2] at hval
        suffices ∀ j, mk (i₁, b₁, ζ₁) j = 1 → i₁ = j from this i₂ hval
        refine i₁.succAboveCases (fun _ ↦ rfl) fun k hk ↦ ?_
        dsimp only [mk] at hk; rw [Fin.insertNth_apply_succAbove] at hk
        cases b₁ <;> fin_cases k <;> simp_all
      subst hi
      have hζeq : ζ₁ = ζ₂ := by
        have h0 := congrFun heq (i₁.succAbove 0)
        dsimp only [mk] at h0
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at h0
        cases b₁ <;> cases b₂ <;> simpa using h0
      subst hζeq
      have hbeq : b₁ = b₂ := by
        have h1 := congrFun heq (i₁.succAbove 1)
        dsimp only [mk] at h1
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at h1
        cases b₁ <;> cases b₂ <;> simp_all
      simp [hbeq]
    · rcases (Finset.mem_filter.mp ht).2 with ⟨ζ', hζ', hm⟩
      have hmem1 : (1 : Fˣ) ∈ Finset.univ.val.map t := by rw [hm]; simp [Multiset.insert_eq_cons]
      rcases Multiset.mem_map.mp hmem1 with ⟨i₀, -, hi₀⟩
      let u : Fin 3 → Fˣ := t ∘ i₀.succAbove
      have hins : Fin.insertNth i₀ 1 u = t := funext fun j ↦
        i₀.succAboveCases (by simp [hi₀]) (fun k ↦ by simp [u]) j
      have h3 : ({u 0, u 1, u 2} : Multiset Fˣ) = {ζ', ζ' ^ 2, ζ' ^ 4} := by
        have h4 : 1 ::ₘ ({u 0, u 1, u 2} : Multiset Fˣ) =
            1 ::ₘ ({ζ', ζ' ^ 2, ζ' ^ 4} : Multiset Fˣ) := by
          have hmu : Finset.univ.val.map t = {1, u 0, u 1, u 2} := by
            rw [← hins, map_insertNth_fin4]
          simpa [Multiset.insert_eq_cons] using hmu.symm.trans hm
        exact (Multiset.cons_inj_right (1 : Fˣ)).mp h4
      have hmem0 : u 0 ∈ ({ζ', ζ' ^ 2, ζ' ^ 4} : Multiset Fˣ) := by
        rw [← h3]; simp [Multiset.insert_eq_cons]
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem0
      have hζ'7 := pow_orderOf_eq_one hζ'
      have hu0_ord : orderOf (u 0) = 7 := by
        rcases hmem0 with h | h | h
        · exact h ▸ hζ'
        · exact h ▸ orderOf_pow_eq_of_coprime hζ' (by decide)
        · exact h ▸ orderOf_pow_eq_of_coprime hζ' (by decide)
      have hu_cyc : ({u 0, u 1, u 2} : Multiset Fˣ) = {u 0, u 0 ^ 2, u 0 ^ 4} := by
        rcases hmem0 with h0 | h0 | h0
        · rw [h3, h0]
        · rw [h3, h0, show (ζ' ^ 2) ^ 2 = ζ' ^ 4 by group, show (ζ' ^ 2) ^ 4 = ζ' by
            rw [show (ζ' ^ 2) ^ 4 = ζ' ^ 7 * ζ' by group, hζ'7, one_mul]]
          simp only [Multiset.insert_eq_cons]
          exact (Multiset.cons_swap ζ' (ζ' ^ 2) {ζ' ^ 4}).trans
            ((Multiset.cons_inj_right (ζ' ^ 2)).mpr (Multiset.cons_swap ζ' (ζ' ^ 4) 0))
        · rw [h3, h0, show (ζ' ^ 4) ^ 2 = ζ' by
            rw [show (ζ' ^ 4) ^ 2 = ζ' ^ 7 * ζ' by group, hζ'7, one_mul],
            show (ζ' ^ 4) ^ 4 = ζ' ^ 2 by
              rw [show (ζ' ^ 4) ^ 4 = (ζ' ^ 7) ^ 2 * ζ' ^ 2 by group, hζ'7]; group]
          simp only [Multiset.insert_eq_cons]
          exact ((Multiset.cons_inj_right ζ').mpr (Multiset.cons_swap (ζ' ^ 2) (ζ' ^ 4) 0)).trans
            (Multiset.cons_swap ζ' (ζ' ^ 4) {ζ' ^ 2})
      have hpair : ({u 1, u 2} : Multiset Fˣ) = {u 0 ^ 2, u 0 ^ 4} := by
        simp only [Multiset.insert_eq_cons] at hu_cyc ⊢
        exact (Multiset.cons_inj_right (u 0)).mp hu_cyc
      have hm1 : u 1 ∈ ({u 0 ^ 2, u 0 ^ 4} : Multiset Fˣ) := by
        rw [← hpair]; simp [Multiset.insert_eq_cons]
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm1
      rcases hm1 with h12 | h14
      · have h24 : u 2 = u 0 ^ 4 := by simpa [Multiset.insert_eq_cons, h12] using hpair
        refine ⟨(i₀, false, u 0), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0_ord⟩⟩⟩, ?_⟩
        rw [← hins]; dsimp only [mk]
        exact congrArg (i₀.insertNth 1) (funext fun k ↦ by fin_cases k <;> simp [h12, h24])
      · have h22 : u 2 = u 0 ^ 2 := by
          have hsw : ({u 0 ^ 2, u 0 ^ 4} : Multiset Fˣ) = {u 0 ^ 4, u 0 ^ 2} :=
            Multiset.cons_swap (u 0 ^ 2) (u 0 ^ 4) 0
          simpa [Multiset.insert_eq_cons, h14] using hpair.trans hsw
        refine ⟨(i₀, true, u 0), Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0_ord⟩⟩⟩, ?_⟩
        rw [← hins]; dsimp only [mk]
        exact congrArg (i₀.insertNth 1) (funext fun k ↦ by fin_cases k <;> simp [h14, h22])
  rw [← hcard]
  simp only [S, R7, Finset.card_product, Finset.card_univ, Fintype.card_fin, Fintype.card_bool,
    card_orderOf_units_eq]
  by_cases h7 : 7 ∣ Fintype.card F - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h h7).elim, ite_eq_left_iff.mpr fun h ↦ (h h7).elim]; decide
  · rw [ite_eq_right_iff.mpr fun h ↦ (h7 h).elim, ite_eq_right_iff.mpr fun h ↦ (h7 h).elim]

private lemma card_filter_4CycleRoot {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (d e₃ : ℕ) (he₂ : 2 < d) (he₄ : 4 < d) (he₃ : e₃ < d) (heq_exp : e₃ ≠ 2 ∧ e₃ ≠ 4)
    (hcop2 : d.Coprime 2) (hcop4 : d.Coprime 4) (hcop3 : d.Coprime e₃)
    (hcyc : ∀ ζ : Fˣ, orderOf ζ = d →
      (ζ ^ 2) ^ 2 = ζ ^ 4 ∧ (ζ ^ 4) ^ 2 = ζ ^ e₃ ∧ (ζ ^ e₃) ^ 2 = ζ)
    {P : (Fin 4 → Fˣ) → Prop} [DecidablePred P]
    (hP : ∀ t, P t ↔
      ∃ ζ : Fˣ, orderOf ζ = d ∧ Finset.univ.val.map t = {ζ, ζ ^ 2, ζ ^ 4, ζ ^ e₃}) :
    ((Finset.univ : Finset (Fin 4 → Fˣ)).filter P).card =
      if d ∣ Fintype.card F - 1 then 6 * Nat.totient d else 0 := by
  let Rd : Finset Fˣ := Finset.univ.filter fun ζ : Fˣ ↦ orderOf ζ = d
  let S : Finset (Equiv.Perm (Fin 3) × Fˣ) := Finset.univ ×ˢ Rd
  let mk : Equiv.Perm (Fin 3) × Fˣ → Fin 4 → Fˣ :=
    fun p ↦ Fin.cons p.2 (![p.2 ^ 2, p.2 ^ 4, p.2 ^ e₃] ∘ p.1)
  have huniv3 : ∀ f : Fin 3 → Fˣ, Finset.univ.val.map f = {f 0, f 1, f 2} := fun f ↦ by
    have h3 : (Finset.univ : Finset (Fin 3)).val = {0, 1, 2} := by decide
    rw [h3]; simp [Multiset.insert_eq_cons]
  have huniv4 : ∀ t : Fin 4 → Fˣ,
      Finset.univ.val.map t = t 0 ::ₘ Finset.univ.val.map (t ∘ Fin.succ) := fun t ↦ by
    rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]; rfl
  have hcard : S.card = ((Finset.univ : Finset (Fin 4 → Fˣ)).filter P).card := by
    refine Finset.card_bij (fun p _ ↦ mk p) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ _ heq ↦ ?_)
      (fun t ht ↦ ?_)
    · rcases p with ⟨π, ζ⟩
      have hζ : orderOf ζ = d := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hP _).mpr ⟨ζ, hζ, ?_⟩⟩
      rw [huniv4]
      change ζ ::ₘ Finset.univ.val.map (![ζ ^ 2, ζ ^ 4, ζ ^ e₃] ∘ π) = {ζ, ζ ^ 2, ζ ^ 4, ζ ^ e₃}
      rw [map_univ_comp_perm, huniv3]; rfl
    · rcases p₁ with ⟨π₁, ζ₁⟩; rcases p₂ with ⟨π₂, ζ₂⟩
      have hζ₁ : orderOf ζ₁ = d := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
      have hζeq : ζ₁ = ζ₂ := by simpa [mk] using congrFun heq 0
      subst hζeq
      have hginj : Function.Injective (![ζ₁ ^ 2, ζ₁ ^ 4, ζ₁ ^ e₃] : Fin 3 → Fˣ) := by
        have h24 := pow_ne_of_ne_lt hζ₁ he₂ he₄ (by omega)
        have h2e := pow_ne_of_ne_lt hζ₁ he₂ he₃ heq_exp.1.symm
        have h4e := pow_ne_of_ne_lt hζ₁ he₄ he₃ heq_exp.2.symm
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
      have hπeq : π₁ = π₂ := Equiv.ext fun k ↦ hginj <| by
        simpa [mk, Function.comp_apply] using congrFun heq k.succ
      simp [hπeq]
    · rcases (hP t).mp (Finset.mem_filter.mp ht).2 with ⟨ζ', hζ', hm⟩
      set ζ₀ : Fˣ := t 0
      have hmem0 : ζ₀ ∈ ({ζ', ζ' ^ 2, ζ' ^ 4, ζ' ^ e₃} : Multiset Fˣ) := by
        rw [← hm, huniv4]; exact Multiset.mem_cons_self _ _
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem0
      have hc' := hcyc ζ' hζ'
      have hfull : Finset.univ.val.map t = {ζ₀, ζ₀ ^ 2, ζ₀ ^ 4, ζ₀ ^ e₃} ∧ orderOf ζ₀ = d := by
        rw [hm]
        rcases hmem0 with h0 | h0 | h0 | h0
        · exact ⟨by rw [h0], h0 ▸ hζ'⟩
        · have hord0 : orderOf ζ₀ = d := h0 ▸ orderOf_pow_eq_of_coprime hζ' hcop2
          have hc0 := hcyc ζ₀ hord0
          have hp2 : ζ₀ ^ 2 = ζ' ^ 4 := by rw [h0, hc'.1]
          have hp4 : ζ₀ ^ 4 = ζ' ^ e₃ := by rw [← hc0.1, hp2, hc'.2.1]
          have hpe : ζ₀ ^ e₃ = ζ' := by rw [← hc0.2.1, hp4, hc'.2.2]
          exact ⟨by rw [hp2, hp4, hpe, h0]; exact ms4_rot4 ζ' (ζ' ^ 2) (ζ' ^ 4) (ζ' ^ e₃), hord0⟩
        · have hord0 : orderOf ζ₀ = d := h0 ▸ orderOf_pow_eq_of_coprime hζ' hcop4
          have hc0 := hcyc ζ₀ hord0
          have hp2 : ζ₀ ^ 2 = ζ' ^ e₃ := by rw [h0, hc'.2.1]
          have hp4 : ζ₀ ^ 4 = ζ' := by rw [← hc0.1, hp2, hc'.2.2]
          have hpe : ζ₀ ^ e₃ = ζ' ^ 2 := by rw [← hc0.2.1, hp4]
          exact ⟨by rw [hp2, hp4, hpe, h0]; exact (ms4_swap_blocks _ _ _ _).symm, hord0⟩
        · have hord0 : orderOf ζ₀ = d := h0 ▸ orderOf_pow_eq_of_coprime hζ' hcop3
          have hc0 := hcyc ζ₀ hord0
          have hp2 : ζ₀ ^ 2 = ζ' := by rw [h0, hc'.2.2]
          have hp4 : ζ₀ ^ 4 = ζ' ^ 2 := by rw [← hc0.1, hp2]
          have hpe : ζ₀ ^ e₃ = ζ' ^ 4 := by rw [← hc0.2.1, hp4, hc'.1]
          exact ⟨by rw [hp2, hp4, hpe, h0]; exact (ms4_rot4 (ζ' ^ e₃) ζ' (ζ' ^ 2) (ζ' ^ 4)).symm,
            hord0⟩
      have htail : Finset.univ.val.map ![ζ₀ ^ 2, ζ₀ ^ 4, ζ₀ ^ e₃] =
          Finset.univ.val.map (t ∘ Fin.succ) := by
        have hc := (Multiset.cons_inj_right ζ₀).mp ((huniv4 t).symm.trans hfull.1)
        simpa [huniv3] using hc.symm
      rcases exists_perm_of_map_univ_eq ![ζ₀ ^ 2, ζ₀ ^ 4, ζ₀ ^ e₃] (t ∘ Fin.succ) htail with
        ⟨π, hπ⟩
      refine ⟨(π, ζ₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hfull.2⟩⟩, funext fun i ↦ Fin.cases rfl (fun k ↦ by
          simpa [mk, Function.comp_apply] using hπ k) i⟩
  rw [← hcard]
  simp only [S, Rd, Finset.card_product, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    card_orderOf_units_eq]
  by_cases hd : d ∣ Fintype.card F - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hd).elim, ite_eq_left_iff.mpr fun h ↦ (h hd).elim]; rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim, ite_eq_right_iff.mpr fun h ↦ (hd h).elim]; simp

/-- Number of tuples `t ∈ T_4` satisfying `IsConfig61d12`: `24` if `5 ∣ q - 1`, and `0`
otherwise. -/
theorem card_filter_isConfig61d12 (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    [DecidablePred (IsConfig61d12 (F := F))] :
    ((Finset.univ : Finset (Fin 4 → Fˣ)).filter IsConfig61d12).card =
      if 5 ∣ Fintype.card F - 1 then 24 else 0 := by
  have h := card_filter_4CycleRoot (F := F) (P := IsConfig61d12) 5 3 (by omega) (by omega)
    (by omega) ⟨by omega, by omega⟩ (by decide) (by decide) (by decide) (fun ζ hζ ↦ by
      have h5 := pow_orderOf_eq_one hζ
      exact ⟨by group, by rw [show (ζ ^ 4) ^ 2 = ζ ^ 5 * ζ ^ 3 by group, h5, one_mul],
        by rw [show (ζ ^ 3) ^ 2 = ζ ^ 5 * ζ by group, h5, one_mul]⟩) (fun _ ↦ Iff.rfl)
  rw [show 6 * Nat.totient 5 = 24 by decide] at h
  exact h

/-- Number of tuples `t ∈ T_4` satisfying `IsConfig61d13`: `48` if `15 ∣ q - 1`, and `0`
otherwise. -/
theorem card_filter_isConfig61d13 (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    [DecidablePred (IsConfig61d13 (F := F))] :
    ((Finset.univ : Finset (Fin 4 → Fˣ)).filter IsConfig61d13).card =
      if 15 ∣ Fintype.card F - 1 then 48 else 0 := by
  have h := card_filter_4CycleRoot (F := F) (P := IsConfig61d13) 15 8 (by omega) (by omega)
    (by omega) ⟨by omega, by omega⟩ (by decide) (by decide) (by decide) (fun ζ hζ ↦ by
      have h15 := pow_orderOf_eq_one hζ
      exact ⟨by group, by group, by rw [show (ζ ^ 8) ^ 2 = ζ ^ 15 * ζ by group, h15, one_mul]⟩)
    (fun _ ↦ Iff.rfl)
  rw [show 6 * Nat.totient 15 = 48 by decide] at h
  exact h

private lemma sum_filter_const_indicator {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℚ) (v : ℚ) (d m c : ℕ)
    (hf : ∀ x, P x → f x = v)
    (hcard : ((Finset.univ : Finset α).filter P).card = if d ∣ m then c else 0) :
    ∑ x ∈ (Finset.univ : Finset α).filter P, f x = (c : ℚ) * factorIndicator d m * v := by
  rw [Finset.sum_congr rfl fun x hx ↦ hf x (Finset.mem_filter.mp hx).2, Finset.sum_const, hcard,
    factorIndicator_def]
  by_cases hd : d ∣ m
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hd).elim, ite_eq_left_iff.mpr fun h ↦ (h hd).elim]
    simp [nsmul_eq_mul]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim, ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
    simp

/-- Unnormalized sum `∑_{t ∈ T_4} b({1, 1, 1, 1}, t)` over a finite field `F` of size `q`. -/
theorem sum_fixedMatrixCount_part1111 (F : Type u) [Field F] [Fintype F] [DecidableEq F] :
    (∑ t : Fin 4 → Fˣ, (fixedMatrixCount F part1111 t : ℚ)) =
      ((Fintype.card F : ℚ) - 1) ^ 4 *
        ((Fintype.card F : ℚ) ^ 6 * (Fintype.card F + 1) ^ 2 *
            ((Fintype.card F : ℚ) ^ 2 + 1) * ((Fintype.card F : ℚ) ^ 2 + Fintype.card F + 1) +
          factorIndicator 3 (Fintype.card F - 1) *
            (12 * (Fintype.card F : ℚ) * (Fintype.card F + 1) +
              6 * (Fintype.card F : ℚ) ^ 2 * (Fintype.card F + 1) ^ 2) +
          48 * (factorIndicator 7 (Fintype.card F - 1) +
            factorIndicator 15 (Fintype.card F - 1)) +
          24 * factorIndicator 5 (Fintype.card F - 1)) := by
  classical
  set q : ℕ := Fintype.card F
  have hcast : ((Fintype.card F - 1 : ℕ) : ℚ) = (q : ℚ) - 1 :=
    Nat.cast_sub (Nat.le_of_lt Fintype.one_lt_card)
  let S_a := (Finset.univ : Finset (Fin 4 → Fˣ)).filter IsConfig61a
  let S_b := (Finset.univ : Finset (Fin 4 → Fˣ)).filter IsConfig61b
  let S_c1 := (Finset.univ : Finset (Fin 4 → Fˣ)).filter IsConfig61c1
  let S_d11 := (Finset.univ : Finset (Fin 4 → Fˣ)).filter IsConfig61d11
  let S_d12 := (Finset.univ : Finset (Fin 4 → Fˣ)).filter IsConfig61d12
  let S_d13 := (Finset.univ : Finset (Fin 4 → Fˣ)).filter IsConfig61d13
  have hpt : ∀ t : Fin 4 → Fˣ,
      (fixedMatrixCount F part1111 t : ℚ) =
        (if t ∈ S_a then (fixedMatrixCount F part1111 t : ℚ) else 0) +
        (if t ∈ S_b then (fixedMatrixCount F part1111 t : ℚ) else 0) +
        (if t ∈ S_c1 then (fixedMatrixCount F part1111 t : ℚ) else 0) +
        (if t ∈ S_d11 then (fixedMatrixCount F part1111 t : ℚ) else 0) +
        (if t ∈ S_d12 then (fixedMatrixCount F part1111 t : ℚ) else 0) +
        (if t ∈ S_d13 then (fixedMatrixCount F part1111 t : ℚ) else 0) := by
    intro t
    have ho := sum_orderOf_of_isConfig (t := t)
    have hdisj : ∀ {A B : Prop} {m n : ℕ}, (A → ∑ i, orderOf (t i) = m) →
        (B → ∑ i, orderOf (t i) = n) → m ≠ n → A → ¬ B :=
      fun hA hB hne a b ↦ hne ((hA a).symm.trans (hB b))
    simp only [S_a, S_b, S_c1, S_d11, S_d12, S_d13, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hmap : Finset.univ.val.map t = Finset.univ.val.map (fun j : Fin 4 ↦ t j ^ 2)
    · rcases (map_univ_eq_sq_iff t).mp hmap with h | h | h | h | h | h
      · simp [h, hdisj ho.1 ho.2.1 (by omega) h, hdisj ho.1 ho.2.2.1 (by omega) h,
          hdisj ho.1 ho.2.2.2.1 (by omega) h, hdisj ho.1 ho.2.2.2.2.1 (by omega) h,
          hdisj ho.1 ho.2.2.2.2.2 (by omega) h]
      · simp [h, hdisj ho.2.1 ho.1 (by omega) h, hdisj ho.2.1 ho.2.2.1 (by omega) h,
          hdisj ho.2.1 ho.2.2.2.1 (by omega) h, hdisj ho.2.1 ho.2.2.2.2.1 (by omega) h,
          hdisj ho.2.1 ho.2.2.2.2.2 (by omega) h]
      · simp [h, hdisj ho.2.2.1 ho.1 (by omega) h, hdisj ho.2.2.1 ho.2.1 (by omega) h,
          hdisj ho.2.2.1 ho.2.2.2.1 (by omega) h, hdisj ho.2.2.1 ho.2.2.2.2.1 (by omega) h,
          hdisj ho.2.2.1 ho.2.2.2.2.2 (by omega) h]
      · simp [h, hdisj ho.2.2.2.1 ho.1 (by omega) h, hdisj ho.2.2.2.1 ho.2.1 (by omega) h,
          hdisj ho.2.2.2.1 ho.2.2.1 (by omega) h, hdisj ho.2.2.2.1 ho.2.2.2.2.1 (by omega) h,
          hdisj ho.2.2.2.1 ho.2.2.2.2.2 (by omega) h]
      · simp [h, hdisj ho.2.2.2.2.1 ho.1 (by omega) h, hdisj ho.2.2.2.2.1 ho.2.1 (by omega) h,
          hdisj ho.2.2.2.2.1 ho.2.2.1 (by omega) h, hdisj ho.2.2.2.2.1 ho.2.2.2.1 (by omega) h,
          hdisj ho.2.2.2.2.1 ho.2.2.2.2.2 (by omega) h]
      · simp [h, hdisj ho.2.2.2.2.2 ho.1 (by omega) h, hdisj ho.2.2.2.2.2 ho.2.1 (by omega) h,
          hdisj ho.2.2.2.2.2 ho.2.2.1 (by omega) h, hdisj ho.2.2.2.2.2 ho.2.2.2.1 (by omega) h,
          hdisj ho.2.2.2.2.2 ho.2.2.2.2.1 (by omega) h]
    · simp [fixedMatrixCount_part1111_eq_zero_of_map_ne hmap]
  have hsplit : (∑ t : Fin 4 → Fˣ, (fixedMatrixCount F part1111 t : ℚ)) =
      (∑ t ∈ S_a, (fixedMatrixCount F part1111 t : ℚ)) +
      (∑ t ∈ S_b, (fixedMatrixCount F part1111 t : ℚ)) +
      (∑ t ∈ S_c1, (fixedMatrixCount F part1111 t : ℚ)) +
      (∑ t ∈ S_d11, (fixedMatrixCount F part1111 t : ℚ)) +
      (∑ t ∈ S_d12, (fixedMatrixCount F part1111 t : ℚ)) +
      (∑ t ∈ S_d13, (fixedMatrixCount F part1111 t : ℚ)) := by
    rw [Finset.sum_congr rfl fun t _ ↦ hpt t]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
  have sum_a : ∑ t ∈ S_a, (fixedMatrixCount F part1111 t : ℚ) =
      (q : ℚ) ^ 6 * ((q : ℚ) - 1) ^ 4 * (q + 1) ^ 2 * (q ^ 2 + 1) * (q ^ 2 + q + 1) := by
    have ha_val : ∀ t ∈ S_a, (fixedMatrixCount F part1111 t : ℚ) =
        (q : ℚ) ^ 6 * ((q : ℚ) - 1) ^ 4 * (q + 1) ^ 2 * (q ^ 2 + 1) * (q ^ 2 + q + 1) :=
      fun t ht ↦ by
        rw [fixedMatrixCount_of_isConfig61a (Finset.mem_filter.mp ht).2]
        push_cast [hcast]; rfl
    rw [Finset.sum_congr rfl ha_val, Finset.sum_const, card_filter_isConfig61a, one_nsmul]
  have sum_b := sum_filter_const_indicator IsConfig61b
    (fun t ↦ (fixedMatrixCount F part1111 t : ℚ)) ((q : ℚ) * ((q : ℚ) - 1) ^ 4 * (q + 1))
    3 (q - 1) 12
    (fun t ht ↦ by rw [fixedMatrixCount_of_isConfig61b ht]; push_cast [hcast]; rfl)
    (card_filter_isConfig61b F)
  have sum_c1 := sum_filter_const_indicator IsConfig61c1
    (fun t ↦ (fixedMatrixCount F part1111 t : ℚ)) (((q : ℚ) - 1) ^ 4) 7 (q - 1) 48
    (fun t ht ↦ by rw [fixedMatrixCount_of_isConfig61c1 ht]; push_cast [hcast]; rfl)
    (card_filter_isConfig61c1 F)
  have sum_d11 := sum_filter_const_indicator IsConfig61d11
    (fun t ↦ (fixedMatrixCount F part1111 t : ℚ)) (((q : ℚ) - 1) ^ 4 * q ^ 2 * (q + 1) ^ 2)
    3 (q - 1) 6
    (fun t ht ↦ by rw [fixedMatrixCount_of_isConfig61d11 ht]; push_cast [hcast]; rfl)
    (card_filter_isConfig61d11 F)
  have sum_d12 := sum_filter_const_indicator IsConfig61d12
    (fun t ↦ (fixedMatrixCount F part1111 t : ℚ)) (((q : ℚ) - 1) ^ 4) 5 (q - 1) 24
    (fun t ht ↦ by rw [fixedMatrixCount_of_isConfig61d12 ht]; push_cast [hcast]; rfl)
    (card_filter_isConfig61d12 F)
  have sum_d13 := sum_filter_const_indicator IsConfig61d13
    (fun t ↦ (fixedMatrixCount F part1111 t : ℚ)) (((q : ℚ) - 1) ^ 4) 15 (q - 1) 48
    (fun t ht ↦ by rw [fixedMatrixCount_of_isConfig61d13 ht]; push_cast [hcast]; rfl)
    (card_filter_isConfig61d13 F)
  rw [hsplit, sum_a, sum_b, sum_c1, sum_d11, sum_d12, sum_d13]
  push_cast; ring

/-- Closed-form Burnside contribution `B({1, 1, 1, 1}) = (q - 1)^4 * b_0` over a finite field `F`
of cardinality `q`. -/
theorem partitionContribution_part1111 (F : Type u) [Field F] [Fintype F] :
    partitionContribution F part1111 =
      ((Fintype.card F : ℚ) - 1) ^ 4 * dimFourTermB0 (Fintype.card F) := by
  classical
  rw [partitionContribution_eq_sum, sum_fixedMatrixCount_part1111, partitionDenom_part1111,
    dimFourTermB0_def]
  push_cast; ring

/-- Normalized contribution identity `B({1, 1, 1, 1}) / (q - 1)^4 = b_0`. -/
theorem partitionContribution_part1111_div (F : Type u) [Field F] [Fintype F] :
    partitionContribution F part1111 / (((Fintype.card F : ℚ) - 1) ^ 4) =
      dimFourTermB0 (Fintype.card F) := by
  rw [partitionContribution_part1111]
  have hq : (1 : ℚ) < (Fintype.card F : ℚ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  exact mul_div_cancel_left₀ (dimFourTermB0 (Fintype.card F)) (pow_ne_zero 4 (by linarith))

/-- Special case of `B({1, 1, 1, 1})` when none of `3, 5, 7` divides `q - 1`. -/
theorem partitionContribution_part1111_of_not_dvd (F : Type u) [Field F] [Fintype F]
    (h3 : ¬ 3 ∣ Fintype.card F - 1) (h5 : ¬ 5 ∣ Fintype.card F - 1)
    (h7 : ¬ 7 ∣ Fintype.card F - 1) :
    partitionContribution F part1111 =
      (Fintype.card F : ℚ) ^ 6 * ((Fintype.card F : ℚ) - 1) ^ 4 *
        ((Fintype.card F : ℚ) + 1) ^ 2 * ((Fintype.card F : ℚ) ^ 2 + 1) *
        ((Fintype.card F : ℚ) ^ 2 + Fintype.card F + 1) / 24 := by
  have h15 : ¬ 15 ∣ Fintype.card F - 1 := fun hd ↦ h3 (dvd_trans (by decide : 3 ∣ 15) hd)
  rw [partitionContribution_part1111, dimFourTermB0_def, factorIndicator_of_not_dvd h3,
    factorIndicator_of_not_dvd h5, factorIndicator_of_not_dvd h7, factorIndicator_of_not_dvd h15]
  ring

end TupleCountsAndContribution

end Papers.arxiv_2310_12368
