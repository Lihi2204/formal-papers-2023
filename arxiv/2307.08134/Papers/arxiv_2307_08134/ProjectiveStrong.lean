module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anamari Nakic, "Additivity
   of symmetric and subspace designs", arXiv:2307.08134, https://arxiv.org/abs/2307.08134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08134.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Strong Additivity of Projective Geometry Designs `PG_d(n, q)` (`arxiv-2307.08134`)

Formalization of Section 4 (`Theorem 4.1` and the `d = n - 1` point-hyperplane specialization) of
Buratti and Nakić, *Additivity of symmetric and subspace designs* (`arXiv:2307.08134`), together
with the `PG_1(2, 2)` counterexample showing that the literal Section 1 definition of strong
additivity fails while the repaired definition holds.

## Main declarations

- `theorem_pg_stronglyAdditive`: for `1 ≤ d ≤ n` and an `(n + 1)`-dimensional vector space `W`
  over a finite field `K` of order `q`, the `d`-subspace design `PG_d(n, q)` (`pgBlocks K W d`) is
  strongly additive under `(Fin [n + 1]_q → ZMod (q ^ d))`.
- `theorem_pg_pointHyperplane_stronglyAdditive`: specialization `d = n - 1` (`2 ≤ n`), showing
  the point-hyperplane symmetric design `pgBlocks K W (n - 1)` is strongly additive under
  `(Fin [n + 1]_q → ZMod (q ^ (n - 1)))`.
- `pg_two_two_isStrongAdditive`: instantiation of `theorem_pg_stronglyAdditive` for `PG_1(2, 2)`
  over `ZMod 2`.
- `pg_two_two_not_isStronglyAdditiveUnderLiteral`: proof that `PG_1(2, 2)` is not strongly
  additive under `(Fin 7 → ZMod 2)` in the literal Section 1 sense
  (`IsStronglyAdditiveUnderLiteral`), since `pgBlocks` has `7` blocks whereas `Fin 7 → ZMod 2`
  contains at least `8` zero-sum `3`-subsets.

## Source correspondence

- `main.tex` (`arXiv:2307.08134`, Section 4, L428–L529):
  - Theorem 4.1 (L433–L524): `theorem_pg_stronglyAdditive`.
  - Remark at L526–L528 (`d = n - 1`): `theorem_pg_pointHyperplane_stronglyAdditive`.
  - Section 1 vs. Section 4 discrepancy on `PG_1(2, 2)`: `pg_two_two_isStrongAdditive`,
    `pg_two_two_not_isStronglyAdditiveUnderLiteral`.
-/

namespace Papers.arxiv_2307_08134

open scoped LinearAlgebra.Projectivization

public section

section QBinomHelpers

private lemma qBinom_one_right_succ (q d : ℕ) :
    qBinom q (d + 1) 1 = qBinom q d 1 + q ^ d := by
  rw [qBinom_one_right, qBinom_one_right, Finset.sum_range_succ]

private lemma qBinom_one_right_strictMono {q : ℕ} (hq : 1 ≤ q) :
    StrictMono (fun m ↦ qBinom q m 1) := by
  intro m₁ m₂ hlt
  dsimp only
  induction m₂ with
  | zero => omega
  | succ m₂ ih =>
    rw [qBinom_one_right_succ]
    have hpow : 1 ≤ q ^ m₂ := Nat.one_le_pow m₂ q hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
    · have := ih h
      omega
    · omega

private lemma qBinom_one_right_int_mul_sub_one {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    ((qBinom q m 1 : ℕ) : ℤ) * ((q : ℤ) - 1) = (q : ℤ) ^ m - 1 := by
  have hnat := qBinom_one_right_mul_sub_one q m
  have hpow : 1 ≤ q ^ m := Nat.one_le_pow m q hq
  have hint := congrArg (Nat.cast : ℕ → ℤ) hnat
  simp only [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one] at hint
  exact hint

private lemma qBinom_n_sub_d_le_of_doubleCount {q n d Jcard : ℕ} (hq : 2 ≤ q) (hdn : d ≤ n)
    (hJv : Jcard ≤ qBinom q (n + 1) 1)
    (hcount : qBinom q (d + 1) 1 * qBinom q n 1 ≤
      Jcard * qBinom q (d + 1) 1 + (qBinom q (n + 1) 1 - Jcard) * qBinom q d 1) :
    qBinom q (n - d) 1 ≤ Jcard := by
  have hq1 : 1 ≤ q := by omega
  have hint := Int.ofNat_le.mpr hcount
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hJv] at hint
  have hstep : ((qBinom q (d + 1) 1 : ℕ) : ℤ) - ((qBinom q d 1 : ℕ) : ℤ) = (q : ℤ) ^ d := by
    have hs := congrArg (Nat.cast : ℕ → ℤ) (qBinom_one_right_succ q d)
    simp only [Nat.cast_add, Nat.cast_pow] at hs
    linarith
  have hdiff : ((qBinom q (d + 1) 1 : ℕ) : ℤ) * ((qBinom q n 1 : ℕ) : ℤ) -
      ((qBinom q (n + 1) 1 : ℕ) : ℤ) * ((qBinom q d 1 : ℕ) : ℤ) ≤ (Jcard : ℤ) * (q : ℤ) ^ d := by
    rw [← hstep]; linarith
  have hqsq_pos : (0 : ℤ) < ((q : ℤ) - 1) ^ 2 := sq_pos_of_pos (by omega)
  have hmul := mul_le_mul_of_nonneg_left hdiff hqsq_pos.le
  have hA := qBinom_one_right_int_mul_sub_one hq1 (d + 1)
  have hB := qBinom_one_right_int_mul_sub_one hq1 n
  have hC := qBinom_one_right_int_mul_sub_one hq1 (n + 1)
  have hD := qBinom_one_right_int_mul_sub_one hq1 d
  have hE := qBinom_one_right_int_mul_sub_one hq1 (n - d)
  have hpow_n : (q : ℤ) ^ n = (q : ℤ) ^ d * (q : ℤ) ^ (n - d) := by
    rw [← pow_add, Nat.add_sub_of_le hdn]
  have hid : ((q : ℤ) - 1) ^ 2 *
      (((qBinom q (d + 1) 1 : ℕ) : ℤ) * ((qBinom q n 1 : ℕ) : ℤ) -
        ((qBinom q (n + 1) 1 : ℕ) : ℤ) * ((qBinom q d 1 : ℕ) : ℤ)) =
      ((q : ℤ) - 1) ^ 2 * (((qBinom q (n - d) 1 : ℕ) : ℤ) * (q : ℤ) ^ d) := by
    calc
      ((q : ℤ) - 1) ^ 2 * (((qBinom q (d + 1) 1 : ℕ) : ℤ) * ((qBinom q n 1 : ℕ) : ℤ) -
          ((qBinom q (n + 1) 1 : ℕ) : ℤ) * ((qBinom q d 1 : ℕ) : ℤ))
          = (((qBinom q (d + 1) 1 : ℕ) : ℤ) * ((q : ℤ) - 1)) *
              (((qBinom q n 1 : ℕ) : ℤ) * ((q : ℤ) - 1)) -
            (((qBinom q (n + 1) 1 : ℕ) : ℤ) * ((q : ℤ) - 1)) *
              (((qBinom q d 1 : ℕ) : ℤ) * ((q : ℤ) - 1)) := by ring
      _ = ((q : ℤ) ^ (d + 1) - 1) * ((q : ℤ) ^ n - 1) -
            ((q : ℤ) ^ (n + 1) - 1) * ((q : ℤ) ^ d - 1) := by rw [hA, hB, hC, hD]
      _ = ((q : ℤ) * (q : ℤ) ^ d - 1) * ((q : ℤ) ^ d * (q : ℤ) ^ (n - d) - 1) -
            ((q : ℤ) * ((q : ℤ) ^ d * (q : ℤ) ^ (n - d)) - 1) * ((q : ℤ) ^ d - 1) := by
          rw [pow_succ', pow_succ', hpow_n]
      _ = ((q : ℤ) - 1) * (q : ℤ) ^ d * ((q : ℤ) ^ (n - d) - 1) := by ring
      _ = ((q : ℤ) - 1) ^ 2 * (((qBinom q (n - d) 1 : ℕ) : ℤ) * (q : ℤ) ^ d) := by
          rw [← hE]; ring
  rw [hid] at hmul
  exact Int.ofNat_le.mp (le_of_mul_le_mul_right (le_of_mul_le_mul_left hmul hqsq_pos)
    (by positivity : (0 : ℤ) < (q : ℤ) ^ d))

end QBinomHelpers

section HyperplaneIncidence

private lemma mem_subspace_iff_submodule_le {K W : Type*} [DivisionRing K] [AddCommGroup W]
    [Module K W] (L : Projectivization.Subspace K W) (x : ℙ K W) :
    x ∈ L ↔ x.submodule ≤ L.submodule := by
  have h := Submodule.mem_projectivization_iff_submodule_le L.submodule x
  rwa [Projectivization.Subspace.submodule.symm_apply_apply] at h

private lemma card_hyperplane_eq {K W : Type*} [Field K] [Fintype K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] {n : ℕ}
    [Fintype { L : Projectivization.Subspace K W // Module.finrank K L.submodule = n }]
    (hW : Module.finrank K W = n + 1) :
    Fintype.card { L : Projectivization.Subspace K W // Module.finrank K L.submodule = n } =
      qBinom (Fintype.card K) (n + 1) 1 := by
  classical
  let _ : Finite W := Module.finite_of_finite K
  let _ : Fintype W := Fintype.ofFinite W
  let e : { L : Projectivization.Subspace K W // Module.finrank K L.submodule = n } ≃
      { U : Submodule K W // Module.finrank K U = n } :=
    { toFun := fun L ↦ ⟨L.1.submodule, L.2⟩
      invFun := fun U ↦ ⟨U.1.projectivization, by
        rw [Projectivization.Subspace.submodule.apply_symm_apply]
        exact U.2⟩
      left_inv := fun L ↦ Subtype.ext (Projectivization.Subspace.submodule.symm_apply_apply L.1)
      right_inv := fun U ↦ Subtype.ext (Projectivization.Subspace.submodule.apply_symm_apply U.1) }
  rw [Fintype.card_congr e, Fintype.card_subtype, Submodule.card_finrank_eq n, hW]
  exact qBinom_symm (Fintype.card K) (n := n + 1) (k := 1) (by omega)

private lemma card_hyperplane_through_point {K W : Type*} [Field K] [Fintype K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] {n : ℕ}
    [Fintype { L : Projectivization.Subspace K W // Module.finrank K L.submodule = n }]
    (hW : Module.finrank K W = n + 1) (hn : 1 ≤ n) (x : ℙ K W)
    [DecidablePred fun π :
      { L : Projectivization.Subspace K W // Module.finrank K L.submodule = n } ↦ x ∈ π.1] :
    (Finset.univ.filter
      (fun π : { L : Projectivization.Subspace K W // Module.finrank K L.submodule = n } ↦
        x ∈ π.1)).card = qBinom (Fintype.card K) n 1 := by
  classical
  rw [Finset.filter_congr_decidable]
  let _ : Finite W := Module.finite_of_finite K
  let _ : Fintype W := Fintype.ofFinite W
  have hx_dim : Module.finrank K x.submodule = 1 := Projectivization.finrank_submodule x
  have hbij :
      (Finset.univ.filter
        (fun π : { L : Projectivization.Subspace K W // Module.finrank K L.submodule = n } ↦
          x ∈ π.1)).card =
        ((Finset.univ : Finset (Submodule K W)).filter
          (fun b : Submodule K W ↦ x.submodule ≤ b ∧ b ≤ ⊤ ∧
            Module.finrank K b = Module.finrank K x.submodule + (n - 1))).card := by
    refine Finset.card_bij (fun π _ ↦ π.1.submodule) ?_ ?_ ?_
    · intro π hπ
      rw [Finset.mem_filter] at hπ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, le_top, ?_⟩
      · exact (mem_subspace_iff_submodule_le π.1 x).mp hπ.2
      · rw [π.2, hx_dim]; omega
    · intro π₁ _ π₂ _ heq
      exact Subtype.ext (Projectivization.Subspace.submodule.injective heq)
    · intro b hb
      rw [Finset.mem_filter] at hb
      have hdim : Module.finrank K b.projectivization.submodule = n := by
        rw [Projectivization.Subspace.submodule.apply_symm_apply, hb.2.2.2, hx_dim]; omega
      refine ⟨⟨b.projectivization, hdim⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Projectivization.Subspace.submodule.apply_symm_apply b⟩
      exact (Submodule.mem_projectivization_iff_submodule_le b x).mpr hb.2.1
  rw [hbij, Submodule.card_le_and_le_and_finrank_eq (u := x.submodule)
    (a := (⊤ : Submodule K W)) le_top (n - 1), finrank_top K W, hW, hx_dim]
  have hsub : n + 1 - 1 = n := by omega
  rw [hsub]
  exact qBinom_symm (Fintype.card K) (n := n) (k := 1) hn

private lemma exists_hyperplane_mem_notMem {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] {n : ℕ} (hW : Module.finrank K W = n + 1) (hn : 1 ≤ n)
    {x₁ x₂ : ℙ K W} (hne : x₁ ≠ x₂) :
    ∃ π : { L : Projectivization.Subspace K W // Module.finrank K L.submodule = n },
      x₁ ∈ π.1 ∧ x₂ ∉ π.1 := by
  let a : Submodule K W := (Projectivization.joinLine x₁ x₂).submodule
  have ha_dim : Module.finrank K a = 2 :=
    Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hne
  have ha_sup : a = x₁.submodule ⊔ x₂.submodule := Projectivization.submodule_joinLine x₁ x₂
  have hx₁_dim : Module.finrank K x₁.submodule = 1 := Projectivization.finrank_submodule x₁
  have hx₂_dim : Module.finrank K x₂.submodule = 1 := Projectivization.finrank_submodule x₂
  obtain ⟨U, hU_dim, hUa⟩ := Submodule.exists_finrank_eq_add_and_inf_eq a x₁.submodule
    (ha_sup ▸ le_sup_left) (d := n - 1) (by rw [hW, ha_dim]; omega)
  have hL_dim : Module.finrank K U.projectivization.submodule = n := by
    rw [Projectivization.Subspace.submodule.apply_symm_apply, hU_dim, hx₁_dim]; omega
  refine ⟨⟨U.projectivization, hL_dim⟩,
    (Submodule.mem_projectivization_iff_submodule_le U x₁).mpr (hUa ▸ inf_le_left), ?_⟩
  intro hx₂
  have hx₂x₁ : x₂.submodule ≤ x₁.submodule :=
    hUa ▸ le_inf ((Submodule.mem_projectivization_iff_submodule_le U x₂).mp hx₂)
      (ha_sup ▸ le_sup_right)
  have heq : x₂.submodule = x₁.submodule :=
    Submodule.eq_of_le_of_finrank_eq hx₂x₁ (by rw [hx₂_dim, hx₁_dim])
  exact hne (Projectivization.submodule_injective heq).symm

private lemma finrank_inf_hyperplane_of_not_le {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] {n d : ℕ} (hW : Module.finrank K W = n + 1)
    {L : Projectivization.Subspace K W} (hL : Module.finrank K L.submodule = d + 1)
    {π : Projectivization.Subspace K W} (hπ : Module.finrank K π.submodule = n)
    (hle : ¬ L ≤ π) :
    Module.finrank K (L ⊓ π).submodule = d := by
  have hle_sub : ¬ L.submodule ≤ π.submodule :=
    fun h ↦ hle (Projectivization.Subspace.submodule.map_rel_iff.mp h)
  have hlt_sub : π.submodule < L.submodule ⊔ π.submodule :=
    lt_of_le_of_ne le_sup_right fun heq ↦ hle_sub (heq ▸ le_sup_left)
  have hlt_dim :
      Module.finrank K π.submodule < Module.finrank K ↥(L.submodule ⊔ π.submodule) :=
    Submodule.finrank_lt_finrank_of_lt hlt_sub
  have hle_top : Module.finrank K ↥(L.submodule ⊔ π.submodule) ≤ n + 1 := by
    simpa [hW] using Submodule.finrank_le (L.submodule ⊔ π.submodule)
  have hsup_dim : Module.finrank K ↥(L.submodule ⊔ π.submodule) = n + 1 := by omega
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq L.submodule π.submodule
  rw [Projectivization.Subspace.submodule_inf]
  omega

private lemma card_hyperplanes_containing_subspace {K W : Type*} [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {n : ℕ}
    (hW : Module.finrank K W = n + 1)
    {J : Finset { L : Projectivization.Subspace K W // Module.finrank K L.submodule = n }}
    (hJ : J.Nonempty) {U : Submodule K W} (hU_le : ∀ π ∈ J, U ≤ π.1.submodule)
    {d' : ℕ} (hU_dim : Module.finrank K U = d' + 1) :
    J.card ≤ qBinom (Fintype.card K) (n - d') 1 := by
  classical
  let _ : Finite W := Module.finite_of_finite K
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨π₀, hπ₀⟩ := hJ
  have hU_le_n : Module.finrank K U ≤ n := by
    simpa [π₀.2] using Submodule.finrank_mono (hU_le π₀ hπ₀)
  have hd'_lt : d' + 1 ≤ n := by omega
  let T := (Finset.univ : Finset (Submodule K W)).filter
    (fun b : Submodule K W ↦ U ≤ b ∧ b ≤ ⊤ ∧
      Module.finrank K b = Module.finrank K U + (n - (d' + 1)))
  have hcard_le : J.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun π ↦ π.1.submodule) ?_ ?_
    · intro π hπ
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU_le π hπ, le_top, ?_⟩)
      rw [π.2, hU_dim]; omega
    · intro π₁ _ π₂ _ heq
      exact Subtype.ext (Projectivization.Subspace.submodule.injective heq)
  have hT_card : T.card = qBinom (Fintype.card K) (n - d') 1 := by
    rw [Submodule.card_le_and_le_and_finrank_eq (u := U) (a := (⊤ : Submodule K W))
      le_top (n - (d' + 1)), finrank_top K W, hW, hU_dim]
    have hsub1 : n + 1 - (d' + 1) = n - d' := by omega
    have hsub2 : n - (d' + 1) = n - d' - 1 := by omega
    rw [hsub1, hsub2]
    exact qBinom_symm (Fintype.card K) (n := n - d') (k := 1) (by omega)
  exact hT_card ▸ hcard_le

end HyperplaneIncidence

section MainTheorem

private lemma pg_strongEmbedding_hyperplane_forward {K W : Type*} [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {n d : ℕ}
    (hW : Module.finrank K W = n + 1)
    {f : ℙ K W → { L : Projectivization.Subspace K W // Module.finrank K L.submodule = n } →
      ZMod (Fintype.card K ^ d)}
    (hf0 : ∀ x π, x ∈ π.1 → f x π = 0) (hf1 : ∀ x π, x ∉ π.1 → f x π = 1)
    {S : Finset (ℙ K W)} (hS : S ∈ pgBlocks K W d) :
    S.card = qBinom (Fintype.card K) (d + 1) 1 ∧ ∑ x ∈ S, f x = 0 := by
  classical
  rcases mem_pgBlocks_iff.mp hS with ⟨L, hLdim, rfl⟩
  refine ⟨by rw [card_subspaceFinset, hLdim], ?_⟩
  ext π
  rw [Finset.sum_apply, Pi.zero_apply]
  have hsum_sdiff :
      ∑ x ∈ subspaceFinset L, f x π =
        ((subspaceFinset L \ subspaceFinset π.1).card : ZMod (Fintype.card K ^ d)) := by
    have hfilt :
        subspaceFinset L \ subspaceFinset π.1 = (subspaceFinset L).filter (fun x ↦ x ∉ π.1) := by
      ext x; simp [mem_subspaceFinset_iff]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ π.1
    · simp [hx, hf0 x π hx]
    · simp [hx, hf1 x π hx]
  rw [hsum_sdiff]
  by_cases hle : L ≤ π.1
  · have hdiff : subspaceFinset L \ subspaceFinset π.1 = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      intro x hx
      rw [mem_subspaceFinset_iff] at hx ⊢
      exact hle hx
    rw [hdiff, Finset.card_empty, Nat.cast_zero]
  · have hinf_dim := finrank_inf_hyperplane_of_not_le hW hLdim π.2 hle
    have hinter_eq : subspaceFinset L ∩ subspaceFinset π.1 = subspaceFinset (L ⊓ π.1) := by
      ext x; simp [mem_subspaceFinset_iff, Projectivization.Subspace.mem_inf_iff]
    have hsplit := Finset.card_sdiff_add_card_inter (subspaceFinset L) (subspaceFinset π.1)
    rw [card_subspaceFinset, hLdim, hinter_eq, card_subspaceFinset, hinf_dim,
      qBinom_one_right_succ] at hsplit
    have hcard_diff : (subspaceFinset L \ subspaceFinset π.1).card = Fintype.card K ^ d := by
      omega
    rw [hcard_diff, ZMod.natCast_self]

private lemma pg_strongEmbedding_hyperplane_backward {K W : Type*} [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {n d : ℕ}
    (hW : Module.finrank K W = n + 1) (hd : 1 ≤ d) (hdn : d ≤ n)
    {f : ℙ K W → { L : Projectivization.Subspace K W // Module.finrank K L.submodule = n } →
      ZMod (Fintype.card K ^ d)}
    (hf0 : ∀ x π, x ∈ π.1 → f x π = 0) (hf1 : ∀ x π, x ∉ π.1 → f x π = 1)
    {S : Finset (ℙ K W)} (hcard : S.card = qBinom (Fintype.card K) (d + 1) 1)
    (hsum : ∑ x ∈ S, f x = 0) :
    S ∈ pgBlocks K W d := by
  classical
  let _ : Finite W := Module.finite_of_finite K
  let _ : Finite (Projectivization.Subspace K W) :=
    Finite.of_equiv (Submodule K W) Projectivization.Subspace.submodule.toEquiv.symm
  let _ : Fintype (Projectivization.Subspace K W) := Fintype.ofFinite _
  let q := Fintype.card K
  let k := qBinom q (d + 1) 1
  let v := qBinom q (n + 1) 1
  let Hyp := { L : Projectivization.Subspace K W // Module.finrank K L.submodule = n }
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q := by omega
  have hS_eq_sum : S.card = qBinom q d 1 + q ^ d := by
    simpa [q, qBinom_one_right_succ q d] using hcard
  have hHyp_card : Fintype.card Hyp = v := card_hyperplane_eq hW
  have hdouble : k * qBinom q n 1 = ∑ π : Hyp, (S ∩ subspaceFinset π.1).card := by
    calc
      k * qBinom q n 1 = ∑ _x ∈ S, qBinom q n 1 := by
        rw [Finset.sum_const, smul_eq_mul, hcard]
      _ = ∑ x ∈ S, ((Finset.univ : Finset Hyp).filter (fun π ↦ x ∈ π.1)).card :=
        Finset.sum_congr rfl fun x _ ↦ (card_hyperplane_through_point hW (by omega) x).symm
      _ = ∑ x ∈ S, ∑ π : Hyp, if x ∈ π.1 then 1 else 0 :=
        Finset.sum_congr rfl fun x _ ↦ Finset.card_filter _ _
      _ = ∑ π : Hyp, ∑ x ∈ S, if x ∈ π.1 then 1 else 0 := Finset.sum_comm
      _ = ∑ π : Hyp, (S ∩ subspaceFinset π.1).card := by
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        have hfilt : S ∩ subspaceFinset π.1 = S.filter (fun x ↦ x ∈ π.1) := by
          ext x; simp [mem_subspaceFinset_iff]
        rw [hfilt, Finset.card_filter]
  let J : Finset Hyp :=
    Finset.univ.filter (fun π ↦ qBinom q d 1 + 1 ≤ (S ∩ subspaceFinset π.1).card)
  have hJ_sub : ∀ π ∈ J, S ⊆ subspaceFinset π.1 := by
    intro π hπ
    rw [Finset.mem_filter] at hπ
    have hsplit := Finset.card_sdiff_add_card_inter S (subspaceFinset π.1)
    have hlt : (S \ subspaceFinset π.1).card < q ^ d := by omega
    have hcast : ((S \ subspaceFinset π.1).card : ZMod (q ^ d)) = 0 := by
      have hπ_sum : ∑ x ∈ S, f x π = 0 := by
        simpa [Finset.sum_apply] using congrFun hsum π
      have hfilt : S \ subspaceFinset π.1 = S.filter (fun x ↦ x ∉ π.1) := by
        ext x; simp [mem_subspaceFinset_iff]
      rw [hfilt, Finset.card_filter, Nat.cast_sum]
      calc
        ∑ x ∈ S, ((if x ∉ π.1 then 1 else 0 : ℕ) : ZMod (q ^ d)) = ∑ x ∈ S, f x π := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : x ∈ π.1
          · simp [hx, hf0 x π hx]
          · simp [hx, hf1 x π hx]
        _ = 0 := hπ_sum
    have hdvd : q ^ d ∣ (S \ subspaceFinset π.1).card := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    exact Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdvd hlt))
  have hsum_le :
      ∑ π : Hyp, (S ∩ subspaceFinset π.1).card ≤
        J.card * k + (v - J.card) * qBinom q d 1 := by
    have hpart := (Finset.sum_sdiff (Finset.subset_univ J)
      (f := fun π : Hyp ↦ (S ∩ subspaceFinset π.1).card)).symm
    have h1 : ∑ π ∈ J, (S ∩ subspaceFinset π.1).card = J.card * k := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun π hπ ↦ by rw [Finset.inter_eq_left.mpr (hJ_sub π hπ), hcard]
    have h2 :
        ∑ π ∈ Finset.univ \ J, (S ∩ subspaceFinset π.1).card ≤ (v - J.card) * qBinom q d 1 := by
      have hcard_compl : (Finset.univ \ J).card = v - J.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hHyp_card]
      rw [← hcard_compl, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun π hπ ↦ ?_
      rw [Finset.mem_sdiff] at hπ
      have hnot := hπ.2
      dsimp only [J] at hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      omega
    omega
  have hJv : J.card ≤ v :=
    (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, hHyp_card])
  have hJ_lb : qBinom q (n - d) 1 ≤ J.card :=
    qBinom_n_sub_d_le_of_doubleCount hq hdn hJv (hdouble ▸ hsum_le)
  let U' : Submodule K W := ⨅ π ∈ J, π.1.submodule
  let S' : Projectivization.Subspace K W := U'.projectivization
  have hS_sub : S ⊆ subspaceFinset S' := fun x hx ↦ by
    rw [mem_subspaceFinset_iff, Submodule.mem_projectivization_iff_submodule_le]
    exact le_iInf fun π ↦ le_iInf fun hπ ↦
      (mem_subspace_iff_submodule_le π.1 x).mp (mem_subspaceFinset_iff.mp (hJ_sub π hπ hx))
  have hS_ne : S.Nonempty := by rw [← Finset.card_pos, hcard]; exact Nat.qBinom_pos q (by omega)
  have hU'_pos : 1 ≤ Module.finrank K U' := by
    obtain ⟨x₀, hx₀⟩ := hS_ne
    have hx₀_le : x₀.submodule ≤ U' :=
      (Submodule.mem_projectivization_iff_submodule_le U' x₀).mp
        (mem_subspaceFinset_iff.mp (hS_sub hx₀))
    simpa [Projectivization.finrank_submodule x₀] using Submodule.finrank_mono hx₀_le
  let d' := Module.finrank K U' - 1
  have hU'_dim : Module.finrank K U' = d' + 1 := by omega
  have hS'_dim : Module.finrank K S'.submodule = d' + 1 := by
    rw [Projectivization.Subspace.submodule.apply_symm_apply, hU'_dim]
  have hd'_le_n : d' ≤ n := by
    have hle_W : Module.finrank K U' ≤ Module.finrank K W := Submodule.finrank_le U'; omega
  have hd_le_d' : d ≤ d' := by
    have hcard_le : qBinom q (d + 1) 1 ≤ (subspaceFinset S').card := by
      simpa [q, ← hcard] using Finset.card_le_card hS_sub
    rw [card_subspaceFinset, hS'_dim] at hcard_le
    have := (qBinom_one_right_strictMono hq1).le_iff_le.mp hcard_le
    omega
  have hd'_le_d : d' ≤ d := by
    rcases J.eq_empty_or_nonempty with hJ_empty | hJ_ne
    · rw [hJ_empty, Finset.card_empty] at hJ_lb
      have hnd : n - d = 0 := by
        by_contra hne; have hpos : 0 < qBinom q (n - d) 1 := Nat.qBinom_pos q (by omega); omega
      omega
    · have hU_le : ∀ π ∈ J, U' ≤ π.1.submodule :=
        fun π hπ ↦ iInf_le_of_le π (iInf_le_of_le hπ le_rfl)
      have hJ_ub : J.card ≤ qBinom q (n - d') 1 :=
        card_hyperplanes_containing_subspace hW hJ_ne hU_le hU'_dim
      have hsub_le : n - d ≤ n - d' :=
        (qBinom_one_right_strictMono hq1).le_iff_le.mp (le_trans hJ_lb hJ_ub)
      omega
  have hd'_eq : d' = d := le_antisymm hd'_le_d hd_le_d'
  have hS'_card : (subspaceFinset S').card = S.card := by
    rw [card_subspaceFinset, hS'_dim, hd'_eq, hcard]
  have hS_eq : S = subspaceFinset S' := Finset.eq_of_subset_of_card_le hS_sub hS'_card.le
  exact mem_pgBlocks_iff.mpr ⟨S', by rw [hS'_dim, hd'_eq], hS_eq.symm⟩

/-- For `1 ≤ d ≤ n` and an `(n + 1)`-dimensional vector space `W` over a finite field `K` of
order `q`, the `d`-subspace design `PG_d(n, q)` (`pgBlocks K W d`) is strongly additive under
`Fin [n + 1]_q → ZMod (q ^ d)`. -/
theorem theorem_pg_stronglyAdditive {K W : Type*} [Field K] [Fintype K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] {n d : ℕ}
    (hW : Module.finrank K W = n + 1) (hd : 1 ≤ d) (hdn : d ≤ n) :
    ∀ [Fintype (ℙ K W)],
      IsStronglyAdditiveUnder
        (Fin (qBinom (Fintype.card K) (n + 1) 1) → ZMod (Fintype.card K ^ d))
        (qBinom (Fintype.card K) (d + 1) 1) (pgBlocks K W d) := by
  intro _
  classical
  let _ : Finite W := Module.finite_of_finite K
  let _ : Finite (Projectivization.Subspace K W) :=
    Finite.of_equiv (Submodule K W) Projectivization.Subspace.submodule.toEquiv.symm
  let _ : Fintype (Projectivization.Subspace K W) := Fintype.ofFinite _
  let q := Fintype.card K
  let Hyp := { L : Projectivization.Subspace K W // Module.finrank K L.submodule = n }
  let f : ℙ K W → Hyp → ZMod (q ^ d) := fun x π ↦ if x ∈ π.1 then 0 else 1
  have hf0 : ∀ x π, x ∈ π.1 → f x π = 0 := fun x π hx ↦ by simp [f, hx]
  have hf1 : ∀ x π, x ∉ π.1 → f x π = 1 := fun x π hx ↦ by simp [f, hx]
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqd_gt1 : 1 < q ^ d := by
    calc
      1 < 2 := by omega
      _ = 2 ^ 1 := by norm_num
      _ ≤ q ^ 1 := Nat.pow_le_pow_left hq 1
      _ ≤ q ^ d := Nat.pow_le_pow_right (by omega) hd
  have : Fact (1 < q ^ d) := ⟨hqd_gt1⟩
  have hHyp_strong : IsStronglyAdditiveUnder (Hyp → ZMod (q ^ d)) (qBinom q (d + 1) 1)
      (pgBlocks K W d) := by
    refine (isStronglyAdditiveUnder_iff (Hyp → ZMod (q ^ d))).mpr ⟨f, ?_, fun S ↦ ?_⟩
    · intro x₁ x₂ hfx
      by_contra hne
      obtain ⟨π, hx₁, hx₂⟩ := exists_hyperplane_mem_notMem hW (by omega) hne
      have hval := congrFun hfx π
      simp [f, hx₁, hx₂] at hval
    · exact ⟨pg_strongEmbedding_hyperplane_forward hW hf0 hf1, fun ⟨hc, hs⟩ ↦
        pg_strongEmbedding_hyperplane_backward hW hd hdn hf0 hf1 hc hs⟩
  have hHyp_card : Fintype.card Hyp = qBinom q (n + 1) 1 := card_hyperplane_eq hW
  let e : Hyp ≃ Fin (qBinom q (n + 1) 1) := Fintype.equivFinOfCardEq hHyp_card
  let eAdd : (Hyp → ZMod (q ^ d)) ≃+ (Fin (qBinom q (n + 1) 1) → ZMod (q ^ d)) :=
    { toFun := fun g i ↦ g (e.symm i)
      invFun := fun h π ↦ h (e π)
      left_inv := fun g ↦ by ext π; simp
      right_inv := fun h ↦ by ext i; simp
      map_add' := fun g₁ g₂ ↦ by ext i; simp }
  exact hHyp_strong.of_addEquiv eAdd

/-- For `2 ≤ n` and an `(n + 1)`-dimensional vector space `W` over a finite field `K` of order
`q`, the point-hyperplane design `PG_{n - 1}(n, q)` is strongly additive under
`Fin [n + 1]_q → ZMod (q ^ (n - 1))`. -/
theorem theorem_pg_pointHyperplane_stronglyAdditive {K W : Type*} [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {n : ℕ}
    (hW : Module.finrank K W = n + 1) (hn : 2 ≤ n) :
    ∀ [Fintype (ℙ K W)],
      IsStronglyAdditiveUnder
        (Fin (qBinom (Fintype.card K) (n + 1) 1) → ZMod (Fintype.card K ^ (n - 1)))
        (qBinom (Fintype.card K) n 1) (pgBlocks K W (n - 1)) := by
  intro _
  have h : IsStronglyAdditiveUnder
      (Fin (qBinom (Fintype.card K) (n + 1) 1) → ZMod (Fintype.card K ^ (n - 1)))
      (qBinom (Fintype.card K) (n - 1 + 1) 1) (pgBlocks K W (n - 1)) :=
    theorem_pg_stronglyAdditive hW (d := n - 1) (by omega) (by omega)
  have hsub : n - 1 + 1 = n := by omega
  rwa [hsub] at h

end MainTheorem

section LiteralCounterexample

private lemma isStronglyAdditiveUnder_fin_zmod_congr {V : Type*} [Fintype V]
    {B : Finset (Finset V)} {a a' b b' k k' : ℕ} (ha : a = a') (hb : b = b') (hk : k = k')
    (h : IsStronglyAdditiveUnder (Fin a → ZMod b) k B) :
    IsStronglyAdditiveUnder (Fin a' → ZMod b') k' B := by
  subst ha hb hk
  exact h

/-- `PG_1(2, 2)` (the Fano plane on `ℙ (ZMod 2) (Fin 3 → ZMod 2)`) is strongly additive under
`Fin 7 → ZMod 2` in the repaired `IsStronglyAdditiveUnder` sense. -/
theorem pg_two_two_isStrongAdditive :
    let _ : Fintype (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
    IsStronglyAdditiveUnder (Fin 7 → ZMod 2) 3
      (pgBlocks (ZMod 2) (Fin 3 → ZMod 2) 1) := by
  intro _
  have hW : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 2 + 1 := by simp
  have h := theorem_pg_stronglyAdditive hW (d := 1) (by omega) (by omega)
  have hq3 : qBinom (Fintype.card (ZMod 2)) (2 + 1) 1 = 7 := by
    rw [ZMod.card, qBinom_two_three_one]
  have hq2 : qBinom (Fintype.card (ZMod 2)) (1 + 1) 1 = 3 := by
    rw [ZMod.card, qBinom_one_right]; decide
  have hqd : Fintype.card (ZMod 2) ^ 1 = 2 := by simp
  exact isStronglyAdditiveUnder_fin_zmod_congr hq3 hqd hq2 h

private def fanoZeroSumTriple (i j : Fin 7) : Finset (Fin 7 → ZMod 2) :=
  {Pi.single i (1 : ZMod 2), Pi.single j (1 : ZMod 2),
    Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2)}

private lemma card_and_sum_fanoZeroSumTriple {i j : Fin 7} (hij : i < j) :
    (fanoZeroSumTriple i j).card = 3 ∧ ∑ x ∈ fanoZeroSumTriple i j, x = 0 := by
  have h12 : (Pi.single i (1 : ZMod 2) : Fin 7 → ZMod 2) ≠ Pi.single j (1 : ZMod 2) := by
    intro h; have hi := congrFun h i; simp [hij.ne] at hi
  have h13 : (Pi.single i (1 : ZMod 2) : Fin 7 → ZMod 2) ≠
      Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2) := by
    intro h; have hj := congrFun h j; simp [hij.ne.symm] at hj
  have h23 : (Pi.single j (1 : ZMod 2) : Fin 7 → ZMod 2) ≠
      Pi.single i (1 : ZMod 2) + Pi.single j (1 : ZMod 2) := by
    intro h; have hi := congrFun h i; simp [hij.ne] at hi
  refine ⟨?_, ?_⟩
  · rw [fanoZeroSumTriple, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  · rw [fanoZeroSumTriple, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · ext r
      simp only [Pi.add_apply, Pi.zero_apply]
      have h2 : ∀ a b : ZMod 2, a + (b + (a + b)) = 0 := by decide
      exact h2 _ _
    · simp [h23]
    · simp [h12, h13]

private lemma fanoZeroSumTriple_inj {i₁ j₁ i₂ j₂ : Fin 7} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (heq : fanoZeroSumTriple i₁ j₁ = fanoZeroSumTriple i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hsupp : ∀ (i j r : Fin 7),
      ((∃ x ∈ fanoZeroSumTriple i j, x r = 1) ↔ r = i ∨ r = j) := by
    intro i j r
    constructor
    · rintro ⟨x, hx, hxr⟩
      rw [fanoZeroSumTriple, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · by_cases hri : r = i <;> [exact Or.inl hri; simp [hri] at hxr]
      · by_cases hrj : r = j <;> [exact Or.inr hrj; simp [hrj] at hxr]
      · by_cases hri : r = i
        · exact Or.inl hri
        · by_cases hrj : r = j <;> [exact Or.inr hrj; simp [hri, hrj] at hxr]
    · rintro (rfl | rfl) <;> exact ⟨Pi.single r 1, by simp [fanoZeroSumTriple], by simp⟩
  have hmem₁ : i₁ = i₂ ∨ i₁ = j₂ :=
    (hsupp i₂ j₂ i₁).mp (heq ▸ (hsupp i₁ j₁ i₁).mpr (Or.inl rfl))
  have hmem₂ : j₁ = i₂ ∨ j₁ = j₂ :=
    (hsupp i₂ j₂ j₁).mp (heq ▸ (hsupp i₁ j₁ j₁).mpr (Or.inr rfl))
  have hmem₃ : i₂ = i₁ ∨ i₂ = j₁ :=
    (hsupp i₁ j₁ i₂).mp (heq.symm ▸ (hsupp i₂ j₂ i₂).mpr (Or.inl rfl))
  have hmem₄ : j₂ = i₁ ∨ j₂ = j₁ :=
    (hsupp i₁ j₁ j₂).mp (heq.symm ▸ (hsupp i₂ j₂ j₂).mpr (Or.inr rfl))
  omega

/-- `PG_1(2, 2)` is *not* strongly additive under `Fin 7 → ZMod 2` in the ambient-group sense
(`IsStronglyAdditiveUnderLiteral`): `pgBlocks (ZMod 2) (Fin 3 → ZMod 2) 1` has `7` blocks, while
`Fin 7 → ZMod 2` contains at least `8` zero-sum `3`-subsets. -/
theorem pg_two_two_not_isStronglyAdditiveUnderLiteral :
    ¬ IsStronglyAdditiveUnderLiteral (Fin 7 → ZMod 2) 3
      (pgBlocks (ZMod 2) (Fin 3 → ZMod 2) 1) := by
  classical
  intro h
  rw [isStronglyAdditiveUnderLiteral_def] at h
  rcases h with ⟨f, _, hrange⟩
  let B := pgBlocks (ZMod 2) (Fin 3 → ZMod 2) 1
  have hB_card : B.card = 7 := by
    have hW : Module.finrank (ZMod 2) (Fin 3 → ZMod 2) = 3 := by simp
    have hq : qBinom (Fintype.card (ZMod 2)) 3 2 = 7 := by
      rw [ZMod.card, qBinom_symm 2 (n := 3) (k := 1) (by omega), qBinom_two_three_one]
    change (pgBlocks (ZMod 2) (Fin 3 → ZMod 2) 1).card = 7
    rw [card_pgBlocks, hW, hq]
  let pairs : Fin 8 → Fin 7 × Fin 7 :=
    ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3)]
  have hpairs_lt : ∀ k : Fin 8, (pairs k).1 < (pairs k).2 := fun k ↦ by fin_cases k <;> decide
  have hpairs_inj : Function.Injective pairs := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [pairs]
  let T : Fin 8 → Finset (Fin 7 → ZMod 2) := fun k ↦ fanoZeroSumTriple (pairs k).1 (pairs k).2
  have hT_inj : Function.Injective T := fun a b hab ↦
    let h := fanoZeroSumTriple_inj (hpairs_lt a) (hpairs_lt b) hab
    hpairs_inj (Prod.ext h.1 h.2)
  have hT_mem : ∀ k : Fin 8, ∃ β : B, Finset.image f β.1 = T k := fun k ↦ by
    have hmem : T k ∈ {S : Finset (Fin 7 → ZMod 2) | S.card = 3 ∧ ∑ g ∈ S, g = 0} :=
      card_and_sum_fanoZeroSumTriple (hpairs_lt k)
    rw [← hrange] at hmem
    rcases Set.mem_range.mp hmem with ⟨β, hβ⟩
    exact ⟨β, by convert hβ⟩
  let g : Fin 8 → B := fun k ↦ Classical.choose (hT_mem k)
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    have ha := Classical.choose_spec (hT_mem a)
    have hb := Classical.choose_spec (hT_mem b)
    change Classical.choose (hT_mem a) = Classical.choose (hT_mem b) at hab
    exact hT_inj (by rw [← ha, ← hb, hab])
  have hle : Fintype.card (Fin 8) ≤ Fintype.card B := Fintype.card_le_of_injective g hg_inj
  rw [Fintype.card_fin, Fintype.card_coe, hB_card] at hle
  omega

end LiteralCounterexample

end

end Papers.arxiv_2307_08134
