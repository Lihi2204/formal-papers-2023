module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Josu Etxezarreta Martinez,
   Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill, "An infinite class of quantum
   codes derived from duadic constacyclic codes", arXiv:2312.06504 (v1),
   https://arxiv.org/abs/2312.06504. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06504.ConstacyclicDuality

/-!
# Splittings of Root-Index Sets `Ω_a` Given by `μ_{-2}`

This module formalizes Section 3 of `arXiv:2312.06504v1`:

* **Proposition `\ref{PP:1}`** (`IsMinimalHermitianDualContaining`,
  `isMinimalHermitianDualContaining_iff_exists_splitting`): an `a`-constacyclic code `C < ⊤` is
  minimal Hermitian dual-containing if and only if there exists a splitting `(X, S₁, S₂)` of `Ω_a`
  given by `μ_{-2}` such that `C` is odd-like with defining set `S₁`.
* **Lemma `\ref{L:2}` & Lemma `\ref{L:1}`** (`fix_coset_negTwo_iff_dvd_two_pow_odd_add_one`,
  `exists_dvd_two_pow_odd_add_one_iff_forall_fix_coset`): divisibility characterization of cosets
  `Z(s)` fixed by `μ_{-2}`.
* **Algorithm `\ref{A:Splitting}`** (`exists_splitting_of_exists_not_fix_coset`): existence of a
  splitting `(X, S₁, S₂)` given by `μ_{-2}` whenever at least one coset in `Ω_a` is not fixed by
  `μ_{-2}`, with `X` equal to the union of all `μ_{-2}`-fixed cosets.
* **Proposition `\ref{P:3}` & Corollary `\ref{C:1}`** (`prop_P3_one`, `prop_P3_two`,
  `cor_C1_exists_omega_splitting`): structure of `4`-cyclotomic cosets and existence of
  splittings of `Ω_ω` when `n = 3^i n_1` (`i ≥ 1`).
* **Proposition `\ref{P:4}` & Corollary `\ref{C:2}`** (`prop_P4`,
  `cor_C2_exists_cyclic_splitting`): structure of `4`-cyclotomic cosets and existence of
  splittings of `Ω_1 = ZMod n` when `n = 3^i n_1` (`i ≥ 1`).

## Source correspondence

* Section 3: `Proposition \ref{PP:1}`, `Lemma \ref{L:1}`, `Lemma \ref{L:2}`,
  `Algorithm \ref{A:Splitting}`, `Proposition \ref{P:3}`, `Corollary \ref{C:1}`,
  `Proposition \ref{P:4}`, `Corollary \ref{C:2}`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Basic action of `μ_{-2}`, defining sets of divisors, and `4`-cyclotomic cosets -/

/-- `μ_{-2}` is injective on `ZMod (orderOf a * n)` for odd `n`. -/
theorem multiplier_negTwo_injective {n : ℕ} (hn : Odd n) (a : GF4ˣ) :
    Function.Injective (multiplier (orderOf a * n) (-2)) := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  have hcop2 : Nat.Coprime 2 (orderOf a * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff (by norm_num)] at hcop4
    exact hcop4
  have hu2 : IsUnit (-2 : ZMod (orderOf a * n)) :=
    IsUnit.neg ((ZMod.isUnit_iff_coprime 2 (orderOf a * n)).mpr hcop2)
  intro x y hxy
  rw [multiplier_apply, multiplier_apply] at hxy
  push_cast at hxy
  exact hu2.mul_left_cancel hxy

/-- `μ_{-2}(Z(s)) = Z(-2 * s)` in `ZMod (orderOf a * n)`. -/
theorem image_negTwo_cyclotomicCoset4 {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    (s : ZMod (orderOf a * n)) :
    (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) (-2)) =
      cyclotomicCoset4 (orderOf a * n) ((-2 : ZMod (orderOf a * n)) * s) := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  ext y
  simp only [Finset.mem_image, cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨j, ?_⟩
    rw [multiplier_apply]
    push_cast
    ring
  · rintro ⟨j, rfl⟩
    refine ⟨s * (4 : ZMod (orderOf a * n)) ^ j, ⟨j, rfl⟩, ?_⟩
    rw [multiplier_apply]
    push_cast
    ring

/-- `μ_2(Z(s)) = Z(2 * s)` in `ZMod (orderOf a * n)`. -/
theorem image_two_cyclotomicCoset4 {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    (s : ZMod (orderOf a * n)) :
    (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) 2) =
      cyclotomicCoset4 (orderOf a * n) (2 * s) := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  ext y
  simp only [Finset.mem_image, cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨j, ?_⟩
    rw [multiplier_apply]
    push_cast
    ring
  · rintro ⟨j, rfl⟩
    refine ⟨s * (4 : ZMod (orderOf a * n)) ^ j, ⟨j, rfl⟩, ?_⟩
    rw [multiplier_apply]
    push_cast
    ring

/-- Applying `μ_{-2}` twice to `Z(s)` returns `Z(s)`. -/
theorem image_negTwo_image_negTwo_cyclotomicCoset4 {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    (s : ZMod (orderOf a * n)) :
    ((cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) (-2))).image
      (multiplier (orderOf a * n) (-2)) = cyclotomicCoset4 (orderOf a * n) s := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn.pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  rw [image_negTwo_cyclotomicCoset4 hn a s, image_negTwo_cyclotomicCoset4 hn a]
  have h4 : (-2 : ZMod (orderOf a * n)) * ((-2 : ZMod (orderOf a * n)) * s) =
      s * (4 : ZMod (orderOf a * n)) ^ 1 := by ring
  rw [h4, cyclotomicCoset4_def, cyclotomicCoset4_def]
  exact ZMod.cyclotomicCoset_eq_of_mem hcop4 ((ZMod.mem_cyclotomicCoset).mpr ⟨1, rfl⟩)

/-- `μ_{-2}` preserves unions of `4`-cyclotomic cosets. -/
theorem image_negTwo_isCyclotomicUnion {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    {S : Finset (ZMod (orderOf a * n))} (hS : IsCyclotomicUnion (orderOf a * n) S) :
    IsCyclotomicUnion (orderOf a * n) (S.image (multiplier (orderOf a * n) (-2))) := by
  intro y hy
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
  rw [multiplier_apply]
  push_cast
  rw [← image_negTwo_cyclotomicCoset4 hn a s]
  exact Finset.image_subset_image (hS s hs)

private lemma isConstacyclicCode_cyclicCodeOfGenPoly_of_dvd {n : ℕ} (hn : 0 < n) (a : GF4ˣ)
    {g : GF4[X]} (hg : g ∣ X ^ n - C (a : GF4)) :
    IsConstacyclicCode a (cyclicCodeOfGenPoly n g) := by
  have : NeZero n := ⟨hn.ne'⟩
  intro v hv
  rw [mem_cyclicCodeOfGenPoly] at hv ⊢
  obtain ⟨q, hq⟩ := hv
  obtain ⟨r, hr⟩ := hg
  refine ⟨X * q - C (v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) * r, ?_⟩
  have hshift := codewordToPoly_constacyclicShift a v
  calc
    codewordToPoly (constacyclicShift GF4 n a v) =
        X * codewordToPoly v -
          C (v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) * (X ^ n - C (a : GF4)) := by
      rw [hshift]
    _ = g * (X * q - C (v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) * r) := by
      rw [hq, hr]; ring

/-- The defining set of any polynomial `g : GF4[X]` is a union of `4`-cyclotomic cosets. -/
theorem isCyclotomicUnion_definingSet {K : Type*} [Field K] [Algebra GF4 K]
    [Algebra.IsAlgebraic GF4 K] {n : ℕ} (hn : 0 < n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) (g : GF4[X]) :
    IsCyclotomicUnion (orderOf a * n) (definingSet n a α g) := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn a
  let := Fintype.ofFinite GF4
  have hcard : Fintype.card GF4 = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  intro s hs x hx_cos
  rw [mem_definingSet_iff] at hs ⊢
  refine ⟨cyclotomicCoset4_subset_omegaSet hn a hs.1 hx_cos, ?_⟩
  have hdvd_min : minpoly GF4 (α ^ s.val) ∣ g := minpoly.dvd GF4 (α ^ s.val) hs.2
  have hdvd_map : (minpoly GF4 (α ^ s.val)).map (algebraMap GF4 K) ∣ g.map (algebraMap GF4 K) :=
    (Polynomial.map_dvd_map' (algebraMap GF4 K)).mpr hdvd_min
  have hmin := ZMod.map_minpoly_pow_val_eq_prod_cyclotomicCoset GF4 hα.1 s
  rw [hcard, ← cyclotomicCoset4_def] at hmin
  rw [hmin] at hdvd_map
  have hlin : (X - C (α ^ x.val)) ∣ ∏ i ∈ cyclotomicCoset4 (orderOf a * n) s, (X - C (α ^ i.val)) :=
    Finset.dvd_prod_of_mem _ hx_cos
  have hroot := Polynomial.dvd_iff_isRoot.mp (hlin.trans hdvd_map)
  rwa [Polynomial.IsRoot, Polynomial.eval_map, ← aeval_def] at hroot

/-- Any monic divisor `g ∣ X ^ n - C (a : GF4)` equals `genPolyOfSet` of its `definingSet`. -/
theorem eq_genPolyOfSet_of_monic_dvd_X_pow_sub_C {K : Type*} [Field K] [Algebra GF4 K]
    [Algebra.IsAlgebraic GF4 K] {n : ℕ} (hn : 0 < n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) {g : GF4[X]} (hg_mon : g.Monic)
    (hg_dvd : g ∣ X ^ n - C (a : GF4)) :
    g = genPolyOfSet hn a hα (isCyclotomicUnion_definingSet hn a hα g) := by
  classical
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn a
  apply Polynomial.map_injective (algebraMap GF4 K) (algebraMap GF4 K).injective
  rw [map_genPolyOfSet]
  have hXn_prod : (X ^ n - C (a : GF4)).map (algebraMap GF4 K) =
      ∏ s ∈ omegaSet n (orderOf a), (X - C (α ^ s.val)) :=
    map_X_pow_sub_C_eq_prod_omegaSet hn hα
  have hg_dvd_K : g.map (algebraMap GF4 K) ∣
      ∏ s ∈ omegaSet n (orderOf a), (X - C (α ^ s.val)) := by
    rw [← hXn_prod]
    exact (Polynomial.map_dvd_map' (algebraMap GF4 K)).mpr hg_dvd
  have hdef_sub : definingSet n a α g ⊆ omegaSet n (orderOf a) :=
    fun s hs ↦ (mem_definingSet_iff.mp hs).1
  have hdef_dvd : (∏ s ∈ definingSet n a α g, (X - C (α ^ s.val))) ∣
      g.map (algebraMap GF4 K) := by
    refine Finset.prod_dvd_of_coprime ?_ fun s hs ↦ ?_
    · intro s₁ _ s₂ _ hne
      refine (Polynomial.irreducible_X_sub_C (α ^ s₁.val)).coprime_iff_not_dvd.mpr ?_
      intro hdvd
      have hroot := Polynomial.dvd_iff_isRoot.mp hdvd
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero] at hroot
      exact hne (ZMod.pow_val_injective hα.1 hroot)
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map, ← aeval_def]
      exact (mem_definingSet_iff.mp hs).2
  have hg_dvd_def : g.map (algebraMap GF4 K) ∣
      ∏ s ∈ definingSet n a α g, (X - C (α ^ s.val)) := by
    rw [← Finset.prod_sdiff hdef_sub] at hg_dvd_K
    have hcop : IsCoprime (g.map (algebraMap GF4 K))
        (∏ s ∈ omegaSet n (orderOf a) \ definingSet n a α g, (X - C (α ^ s.val))) := by
      refine Finset.prod_induction _ (IsCoprime (g.map (algebraMap GF4 K)))
        (fun _ _ h₁ h₂ ↦ h₁.mul_right h₂) isCoprime_one_right fun s hs ↦ ?_
      rw [Finset.mem_sdiff] at hs
      refine ((Polynomial.irreducible_X_sub_C (α ^ s.val)).coprime_iff_not_dvd.mpr ?_).symm
      intro hdvd
      apply hs.2
      rw [mem_definingSet_iff]
      refine ⟨hs.1, ?_⟩
      have hroot := Polynomial.dvd_iff_isRoot.mp hdvd
      rwa [Polynomial.IsRoot, Polynomial.eval_map, ← aeval_def] at hroot
    exact hcop.dvd_of_dvd_mul_left hg_dvd_K
  exact Polynomial.eq_of_monic_of_associated (hg_mon.map _)
    (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _)
    (associated_of_dvd_dvd hg_dvd_def hdef_dvd)

/-! ### Proposition `\ref{PP:1}`: Minimal Hermitian dual-containing constacyclic codes -/

/-- A proper `a`-constacyclic code `C < ⊤` is *minimal Hermitian dual-containing* if `C^{⊥_h} ≤ C`
and no proper `a`-constacyclic subcode `D < C` is Hermitian dual-containing. -/
def IsMinimalHermitianDualContaining {n : ℕ} (a : GF4ˣ) (C : LinearCode GF4 (Fin n)) : Prop :=
  IsConstacyclicCode a C ∧ IsHermitianDualContaining C ∧ C < ⊤ ∧
    ∀ D : LinearCode GF4 (Fin n),
      IsConstacyclicCode a D → IsHermitianDualContaining D → D ≤ C → D = C

/-- **Proposition `\ref{PP:1}`**: For odd `n` and `a ∈ 𝔽₄ˣ`, an `a`-constacyclic code `C` with
defining set `A ⊆ Ω_a` (`A` a union of `4`-cyclotomic cosets) is minimal Hermitian dual-containing
if and only if there exists a splitting `(X, A, S₂)` of `Ω_a` given by `μ_{-2}`. -/
theorem isMinimalHermitianDualContaining_iff_exists_splitting
    {K : Type*} [Field K] [Algebra GF4 K] [Algebra.IsAlgebraic GF4 K]
    {n : ℕ} (hn : Odd n) (a : GF4ˣ) {α : K} (hα : IsConstacyclicRoot n a α)
    {A : Finset (ZMod (orderOf a * n))}
    (hA_sub : A ⊆ omegaSet n (orderOf a)) (hA_union : IsCyclotomicUnion (orderOf a * n) A) :
    IsMinimalHermitianDualContaining a
        (cyclicCodeOfGenPoly n (genPolyOfSet hn.pos a hα hA_union)) ↔
      ∃ X S₂ : Finset (ZMod (orderOf a * n)), IsSplitting n a X A S₂ (-2) := by
  have hn_pos : 0 < n := hn.pos
  have : NeZero n := ⟨hn_pos.ne'⟩
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn_pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  have hinj2 := multiplier_negTwo_injective hn a
  set C := cyclicCodeOfGenPoly n (genPolyOfSet hn_pos a hα hA_union)
  constructor
  · rintro ⟨_, hC_dual, hC_lt, hC_min⟩
    have hA_ne : A.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hA0
      apply hC_lt.ne
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_cyclicCodeOfGenPoly_genPolyOfSet hn_pos a hα hA_sub hA_union,
        hA0, Finset.card_empty, Nat.sub_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hdisj : Disjoint A (A.image (multiplier (orderOf a * n) (-2))) :=
      (isHermitianDualContaining_iff_disjoint_negTwo hn a hα hA_sub hA_union).mp hC_dual
    set S₂ := A.image (multiplier (orderOf a * n) (-2))
    set X := omegaSet n (orderOf a) \ (A ∪ S₂)
    have hS₂_sub : S₂ ⊆ omegaSet n (orderOf a) := by
      intro y hy
      obtain ⟨s, hsA, rfl⟩ := Finset.mem_image.mp hy
      rw [multiplier_apply]; push_cast
      exact neg_two_mul_mem_omegaSet hn_pos a (hA_sub hsA)
    have hS₂_card : S₂.card = A.card := Finset.card_image_of_injective A hinj2
    have hX_ne : X.Nonempty := by
      rw [← Finset.card_pos]
      have hunion_sub : A ∪ S₂ ⊆ omegaSet n (orderOf a) := Finset.union_subset hA_sub hS₂_sub
      have hunion_le : (A ∪ S₂).card ≤ (omegaSet n (orderOf a)).card :=
        Finset.card_le_card hunion_sub
      have hunion_card : (A ∪ S₂).card = 2 * A.card := by
        rw [Finset.card_union_of_disjoint hdisj, hS₂_card]; ring
      rw [Finset.card_sdiff_of_subset hunion_sub]
      rw [card_omegaSet hn_pos a, hunion_card] at hunion_le ⊢
      obtain ⟨k, hk⟩ := hn
      omega
    have hmap_S₂ : S₂.image (multiplier (orderOf a * n) (-2)) = A := by
      ext y
      simp only [S₂, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨s, hsA, rfl⟩, rfl⟩
        have h4 : multiplier (orderOf a * n) (-2) (multiplier (orderOf a * n) (-2) s) =
            s * (4 : ZMod (orderOf a * n)) ^ 1 := by
          rw [multiplier_apply, multiplier_apply]; push_cast; ring
        rw [h4]
        exact hA_union s hsA ((ZMod.mem_cyclotomicCoset).mpr ⟨1, rfl⟩)
      · intro hyA
        have h3 : y * (4 : ZMod (orderOf a * n)) ^ (orderOf (4 : ZMod (orderOf a * n)) - 1) ∈
            cyclotomicCoset4 (orderOf a * n) y :=
          (ZMod.mem_cyclotomicCoset).mpr ⟨_, rfl⟩
        have hmemA := hA_union y hyA h3
        refine ⟨_, ⟨_, hmemA, rfl⟩, ?_⟩
        rw [multiplier_apply, multiplier_apply]; push_cast
        have hord_pos : 0 < orderOf (4 : ZMod (orderOf a * n)) :=
          orderOf_pos_iff.mpr ((ZMod.isUnit_iff_coprime 4 (orderOf a * n)).mpr hcop4).isOfFinOrder
        calc
          (-2 : ZMod (orderOf a * n)) * ((-2 : ZMod (orderOf a * n)) *
              (y * (4 : ZMod (orderOf a * n)) ^ (orderOf (4 : ZMod (orderOf a * n)) - 1))) =
              y * (4 : ZMod (orderOf a * n)) ^ (orderOf (4 : ZMod (orderOf a * n)) - 1 + 1) := by
            rw [pow_succ]; ring
          _ = y * (4 : ZMod (orderOf a * n)) ^ orderOf (4 : ZMod (orderOf a * n)) := by
            rw [Nat.sub_add_cancel hord_pos]
          _ = y := by rw [pow_orderOf_eq_one, mul_one]
    have hfix_X : ∀ s ∈ X,
        (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) (-2)) =
          cyclotomicCoset4 (orderOf a * n) s := by
      intro s hsX
      by_contra hne_fix
      have hsO : s ∈ omegaSet n (orderOf a) := (Finset.mem_sdiff.mp hsX).1
      have hs_notAS₂ : s ∉ A ∪ S₂ := (Finset.mem_sdiff.mp hsX).2
      have hs_notA : s ∉ A := fun h ↦ hs_notAS₂ (Finset.mem_union_left _ h)
      have hcos_sub : cyclotomicCoset4 (orderOf a * n) s ⊆ omegaSet n (orderOf a) :=
        cyclotomicCoset4_subset_omegaSet hn_pos a hsO
      have hcos_disj : Disjoint (cyclotomicCoset4 (orderOf a * n) s)
          ((cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) (-2))) := by
        rw [image_negTwo_cyclotomicCoset4 hn a s, cyclotomicCoset4_def, cyclotomicCoset4_def]
        rcases ZMod.cyclotomicCoset_eq_or_disjoint hcop4 s
            ((-2 : ZMod (orderOf a * n)) * s) with heq | hdisj'
        · exfalso
          apply hne_fix
          rw [image_negTwo_cyclotomicCoset4 hn a s, cyclotomicCoset4_def, cyclotomicCoset4_def, heq]
        · exact hdisj'
      set A' := A ∪ cyclotomicCoset4 (orderOf a * n) s
      have hA'_sub : A' ⊆ omegaSet n (orderOf a) := Finset.union_subset hA_sub hcos_sub
      have hA'_union : IsCyclotomicUnion (orderOf a * n) A' := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxA | hxC
        · exact (hA_union x hxA).trans Finset.subset_union_left
        · have heq := ZMod.cyclotomicCoset_eq_of_mem hcop4 hxC
          rw [cyclotomicCoset4_def, heq]
          exact Finset.subset_union_right
      have hA'_disj : Disjoint A' (A'.image (multiplier (orderOf a * n) (-2))) := by
        rw [Finset.image_union, Finset.disjoint_union_left, Finset.disjoint_union_right,
          Finset.disjoint_union_right]
        refine ⟨⟨hdisj, ?_⟩, ⟨?_, hcos_disj⟩⟩
        · rw [Finset.disjoint_left]
          intro x hxA hxC2
          obtain ⟨y, hyC, rfl⟩ := Finset.mem_image.mp hxC2
          have hy_eq := ZMod.cyclotomicCoset_eq_of_mem hcop4 hyC
          have hs_mem_y : s ∈ cyclotomicCoset4 (orderOf a * n) y := by
            rw [cyclotomicCoset4_def, hy_eq]
            exact ZMod.self_mem_cyclotomicCoset _ _ _
          have hs_img : multiplier (orderOf a * n) (-2) s ∈
              (cyclotomicCoset4 (orderOf a * n) y).image (multiplier (orderOf a * n) (-2)) :=
            Finset.mem_image_of_mem _ hs_mem_y
          have hs_neg2_in_A : multiplier (orderOf a * n) (-2) s ∈ A := by
            rw [image_negTwo_cyclotomicCoset4 hn a y] at hs_img
            have hmul_y : (-2 : ZMod (orderOf a * n)) * y = multiplier (orderOf a * n) (-2) y := by
              rw [multiplier_apply]; push_cast; rfl
            rw [hmul_y] at hs_img
            exact hA_union _ hxA hs_img
          have hs4_in_S₂ : multiplier (orderOf a * n) (-2) (multiplier (orderOf a * n) (-2) s) ∈
              S₂ :=
            Finset.mem_image_of_mem _ hs_neg2_in_A
          have h4s : multiplier (orderOf a * n) (-2) (multiplier (orderOf a * n) (-2) s) =
              s * ((4 : ℕ) : ZMod (orderOf a * n)) ^ 1 := by
            rw [multiplier_apply, multiplier_apply]; push_cast; ring
          have hs_in_cos4 : s ∈ cyclotomicCoset4 (orderOf a * n)
              (multiplier (orderOf a * n) (-2) (multiplier (orderOf a * n) (-2) s)) := by
            rw [h4s, cyclotomicCoset4_def,
              ZMod.cyclotomicCoset_eq_of_mem hcop4 ((ZMod.mem_cyclotomicCoset).mpr ⟨1, rfl⟩)]
            exact ZMod.self_mem_cyclotomicCoset _ _ _
          have hs_in_S₂ : s ∈ S₂ :=
            image_negTwo_isCyclotomicUnion hn a hA_union _ hs4_in_S₂ hs_in_cos4
          exact hs_notAS₂ (Finset.mem_union_right _ hs_in_S₂)
        · rw [Finset.disjoint_left]
          intro x hxC hxS₂
          obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.mp hxS₂
          have heq := ZMod.cyclotomicCoset_eq_of_mem hcop4 hxC
          have hs_mem_y :
              s ∈ cyclotomicCoset4 (orderOf a * n) (multiplier (orderOf a * n) (-2) y) := by
            rw [cyclotomicCoset4_def, heq]
            exact ZMod.self_mem_cyclotomicCoset _ _ _
          have hs_in_S₂ : s ∈ S₂ :=
            image_negTwo_isCyclotomicUnion hn a hA_union _
              (Finset.mem_image_of_mem _ hyA) hs_mem_y
          exact hs_notAS₂ (Finset.mem_union_right _ hs_in_S₂)
      set D := cyclicCodeOfGenPoly n (genPolyOfSet hn_pos a hα hA'_union)
      have hD_const : IsConstacyclicCode a D :=
        isConstacyclicCode_cyclicCodeOfGenPoly_of_dvd hn_pos a
          (genPolyOfSet_dvd_X_pow_sub_C hn_pos a hα hA'_sub hA'_union)
      have hD_dual : IsHermitianDualContaining D :=
        (isHermitianDualContaining_iff_disjoint_negTwo hn a hα hA'_sub hA'_union).mpr hA'_disj
      have hD_le : D ≤ C := by
        apply cyclicCodeOfGenPoly_antitone
        rw [← Polynomial.map_dvd_map' (algebraMap GF4 K), map_genPolyOfSet, map_genPolyOfSet,
          ← Finset.prod_sdiff (Finset.subset_union_left : A ⊆ A')]
        exact dvd_mul_left _ _
      have hDC := hC_min D hD_const hD_dual hD_le
      have hA'_lt_n : A'.card < n := by
        by_cases heq_O : A' = omegaSet n (orderOf a)
        · exfalso
          have hS₂'_card : (A'.image (multiplier (orderOf a * n) (-2))).card = A'.card :=
            Finset.card_image_of_injective A' hinj2
          have hunion_le : (A' ∪ A'.image (multiplier (orderOf a * n) (-2))).card ≤
              (omegaSet n (orderOf a)).card := by
            refine Finset.card_le_card (Finset.union_subset hA'_sub ?_)
            intro z hz
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
            rw [multiplier_apply]; push_cast
            exact neg_two_mul_mem_omegaSet hn_pos a (hA'_sub hw)
          rw [Finset.card_union_of_disjoint hA'_disj, hS₂'_card, heq_O,
            card_omegaSet hn_pos a] at hunion_le
          omega
        · calc A'.card < (omegaSet n (orderOf a)).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA'_sub, heq_O⟩)
            _ = n := card_omegaSet hn_pos a
      have hdeg : (genPolyOfSet hn_pos a hα hA'_union).degree < (n : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree
          (monic_genPolyOfSet hn_pos a hα hA'_union).ne_zero, natDegree_genPolyOfSet]
        exact Nat.cast_lt.mpr hA'_lt_n
      have hs_in_A : s ∈ A := by
        have hfin_eq := congrArg (fun M : LinearCode GF4 (Fin n) ↦ Module.finrank GF4 M) hDC
        rw [finrank_cyclicCodeOfGenPoly_genPolyOfSet hn_pos a hα hA'_sub hA'_union,
          finrank_cyclicCodeOfGenPoly_genPolyOfSet hn_pos a hα hA_sub hA_union] at hfin_eq
        have hA_le_n : A.card ≤ n := by
          simpa [card_omegaSet hn_pos a] using Finset.card_le_card hA_sub
        have hA_eq_A' : A = A' :=
          Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
        have hsA' : s ∈ A' := Finset.mem_union_right _ (ZMod.self_mem_cyclotomicCoset _ _ _)
        rwa [← hA_eq_A'] at hsA'
      exact hs_notA hs_in_A
    refine ⟨X, S₂, ?_⟩
    refine
      { coprime_mul := ?_
        isUnion_X := ?_
        isUnion_S₁ := hA_union
        isUnion_S₂ := image_negTwo_isCyclotomicUnion hn a hA_union
        union_eq := ?_
        nonempty_X := hX_ne
        nonempty_S₁ := hA_ne
        nonempty_S₂ := hA_ne.image _
        disjoint_XS₁ := ?_
        disjoint_XS₂ := ?_
        disjoint_S₁S₂ := hdisj
        map_S₁ := rfl
        map_S₂ := hmap_S₂
        fix_coset := hfix_X }
    · have hcop2 : Nat.Coprime 2 (orderOf a * n) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff (by norm_num)] at hcop4
        exact hcop4
      have h1 : ((-2 : ℤ)).natAbs = 2 := rfl
      rw [Int.gcd, h1]
      exact hcop2
    · intro s hsX x hx_cos
      rw [Finset.mem_sdiff] at hsX ⊢
      refine ⟨cyclotomicCoset4_subset_omegaSet hn_pos a hsX.1 hx_cos, fun hxAS₂ ↦ hsX.2 ?_⟩
      have heq := ZMod.cyclotomicCoset_eq_of_mem hcop4 hx_cos
      have hs_in_x : s ∈ cyclotomicCoset4 (orderOf a * n) x := by
        rw [cyclotomicCoset4_def, heq]
        exact ZMod.self_mem_cyclotomicCoset _ _ _
      rcases Finset.mem_union.mp hxAS₂ with hxA | hxS₂
      · exact Finset.mem_union_left _ (hA_union x hxA hs_in_x)
      · exact Finset.mem_union_right _
          (image_negTwo_isCyclotomicUnion hn a hA_union x hxS₂ hs_in_x)
    · ext x
      simp only [X, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ((hx | hxA) | hxS₂)
        · exact hx.1
        · exact hA_sub hxA
        · exact hS₂_sub hxS₂
      · intro hxO
        by_cases hxAS₂ : x ∈ A ∪ S₂
        · rcases Finset.mem_union.mp hxAS₂ with hxA | hxS₂
          · exact Or.inl (Or.inr hxA)
          · exact Or.inr hxS₂
        · exact Or.inl (Or.inl ⟨hxO, Finset.mem_union.not.mp hxAS₂⟩)
    · rw [Finset.disjoint_left]
      intro x hxX hxA
      exact (Finset.mem_sdiff.mp hxX).2 (Finset.mem_union_left _ hxA)
    · rw [Finset.disjoint_left]
      intro x hxX hxS₂
      exact (Finset.mem_sdiff.mp hxX).2 (Finset.mem_union_right _ hxS₂)
  · rintro ⟨X, S₂, hsp⟩
    refine ⟨isConstacyclicCode_cyclicCodeOfGenPoly_of_dvd hn_pos a
      (genPolyOfSet_dvd_X_pow_sub_C hn_pos a hα hA_sub hA_union), ?_, ?_, ?_⟩
    · rw [isHermitianDualContaining_iff_disjoint_negTwo hn a hα hA_sub hA_union, hsp.map_S₁]
      exact hsp.disjoint_S₁S₂
    · rw [lt_iff_le_and_ne]
      refine ⟨le_top, fun htop ↦ ?_⟩
      have hdim := congrArg (fun M : LinearCode GF4 (Fin n) ↦ Module.finrank GF4 M) htop
      rw [finrank_cyclicCodeOfGenPoly_genPolyOfSet hn_pos a hα hA_sub hA_union,
        finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
      have hcard_pos := hsp.nonempty_S₁.card_pos
      omega
    · intro D hD_const hD_dual hD_le
      obtain ⟨g_D, ⟨hg_mon, hg_dvd, rfl⟩, _⟩ :=
        exists_unique_monic_genPoly_of_isConstacyclicCode hn_pos a hD_const
      set B := definingSet n a α g_D
      have hB_sub : B ⊆ omegaSet n (orderOf a) := fun s hs ↦ (mem_definingSet_iff.mp hs).1
      have hB_union := isCyclotomicUnion_definingSet hn_pos a hα g_D
      have hg_D_eq := eq_genPolyOfSet_of_monic_dvd_X_pow_sub_C hn_pos a hα hg_mon hg_dvd
      have hB_disj : Disjoint B (B.image (multiplier (orderOf a * n) (-2))) := by
        rw [← isHermitianDualContaining_iff_disjoint_negTwo hn a hα hB_sub hB_union, ← hg_D_eq]
        exact hD_dual
      have hA_sub_B : A ⊆ B := by
        intro s hsA
        have hsA_def : s ∈ definingSet n a α (genPolyOfSet hn_pos a hα hA_union) := by
          rwa [definingSet_genPolyOfSet hn_pos a hα hA_sub hA_union]
        have hB_lt_n : B.card < n := by
          have hunion_le : (B ∪ B.image (multiplier (orderOf a * n) (-2))).card ≤
              (omegaSet n (orderOf a)).card := by
            refine Finset.card_le_card (Finset.union_subset hB_sub ?_)
            intro z hz
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
            rw [multiplier_apply]; push_cast
            exact neg_two_mul_mem_omegaSet hn_pos a (hB_sub hw)
          rw [Finset.card_union_of_disjoint hB_disj,
            Finset.card_image_of_injective B hinj2, card_omegaSet hn_pos a] at hunion_le
          have hA_pos : 1 ≤ A.card := hsp.nonempty_S₁.card_pos
          omega
        have hdeg : (genPolyOfSet hn_pos a hα hB_union).degree < (n : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree
            (monic_genPolyOfSet hn_pos a hα hB_union).ne_zero, natDegree_genPolyOfSet]
          exact Nat.cast_lt.mpr hB_lt_n
        have hmem_D : polyToCodeword n (genPolyOfSet hn_pos a hα hB_union) ∈
            cyclicCodeOfGenPoly n g_D := by
          conv_lhs => rw [hg_D_eq]
          exact polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg dvd_rfl
        have hmem_C := hD_le hmem_D
        rw [mem_cyclicCodeOfGenPoly, codewordToPoly_polyToCodeword_of_degree_lt hdeg] at hmem_C
        obtain ⟨q, hq⟩ := hmem_C
        rw [mem_definingSet_iff]
        refine ⟨hA_sub hsA, ?_⟩
        have hev := congrArg (Polynomial.aeval (α ^ s.val)) hq
        rw [map_mul, (mem_definingSet_iff.mp hsA_def).2, zero_mul] at hev
        rw [hg_D_eq]
        exact hev
      have hBA_eq : B = A := by
        apply Finset.Subset.antisymm _ hA_sub_B
        intro s hsB
        by_contra hs_notA
        have hsO := hB_sub hsB
        rw [← hsp.union_eq, Finset.mem_union, Finset.mem_union] at hsO
        rcases hsO with (hsX | hsA) | hsS₂
        · have hs_fix := hsp.fix_coset s hsX
          have hs_mem_img : s ∈
              (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) (-2)) := by
            rw [hs_fix, cyclotomicCoset4_def]
            exact ZMod.self_mem_cyclotomicCoset _ _ _
          obtain ⟨y, hy_cos, hy_eq⟩ := Finset.mem_image.mp hs_mem_img
          have hyB : y ∈ B := hB_union s hsB hy_cos
          exact Finset.disjoint_left.mp hB_disj hsB (hy_eq ▸ Finset.mem_image_of_mem _ hyB)
        · exact hs_notA hsA
        · rw [← hsp.map_S₁] at hsS₂
          obtain ⟨y, hyA, hy_eq⟩ := Finset.mem_image.mp hsS₂
          exact Finset.disjoint_left.mp hB_disj hsB
            (hy_eq ▸ Finset.mem_image_of_mem _ (hA_sub_B hyA))
      rw [hg_D_eq]
      congr 1
      subst hBA_eq
      rfl

/-! ### Lemma `\ref{L:2}` & Lemma `\ref{L:1}`: Divisibility criterion for `μ_{-2}(Z(s)) = Z(s)` -/

/-- **Lemma `\ref{L:2}`**: For odd `n`, `a ∈ 𝔽₄ˣ` of order `t`, and `s ∈ Ω_a` with `m = gcd(n, s)`,
`μ_{-2}(Z(s)) = Z(s)` if and only if `t * (n / m) ∣ 2 ^ (2 * j - 1) + 1` for some
`1 ≤ j ≤ orderOf (4 : ZMod (t * n))`. -/
theorem fix_coset_negTwo_iff_dvd_two_pow_odd_add_one {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    {s : ZMod (orderOf a * n)} (hs : s ∈ omegaSet n (orderOf a)) :
    (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) (-2)) =
        cyclotomicCoset4 (orderOf a * n) s ↔
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ orderOf (4 : ZMod (orderOf a * n)) ∧
        (orderOf a * (n / Nat.gcd n s.val)) ∣ 2 ^ (2 * j - 1) + 1 := by
  have hn_pos : 0 < n := hn.pos
  have hmul_ne : NeZero (orderOf a * n) := neZero_orderOf_mul hn_pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  have hcop2 : Nat.Coprime 2 (orderOf a * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff (by norm_num)] at hcop4
    exact hcop4
  have hu4 : IsUnit (4 : ZMod (orderOf a * n)) :=
    (ZMod.isUnit_iff_coprime 4 (orderOf a * n)).mpr hcop4
  have hr_pos : 0 < orderOf (4 : ZMod (orderOf a * n)) :=
    orderOf_pos_iff.mpr hu4.isOfFinOrder
  have hcop_t_s : Nat.Coprime (orderOf a) s.val := by
    rw [omegaSet_def, Finset.mem_image] at hs
    obtain ⟨k, hk, hsk⟩ := hs
    have hval : s.val = (k * orderOf a + 1) % (orderOf a * n) := by
      rw [← hsk, ZMod.val_natCast]
    rw [hval]
    have hcop_base : Nat.Coprime (orderOf a) (k * orderOf a + 1) := by
      rw [Nat.coprime_comm]
      simp
    rw [Nat.coprime_iff_gcd_eq_one] at hcop_base ⊢
    set g := Nat.gcd (orderOf a) ((k * orderOf a + 1) % (orderOf a * n))
    have hg1 : g ∣ orderOf a := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ (k * orderOf a + 1) % (orderOf a * n) := Nat.gcd_dvd_right _ _
    have hg3 : g ∣ k * orderOf a + 1 := by
      rw [← Nat.mod_add_div (k * orderOf a + 1) (orderOf a * n)]
      exact dvd_add hg2 (dvd_mul_of_dvd_left (dvd_trans hg1 (dvd_mul_right _ _)) _)
    exact Nat.dvd_antisymm (hcop_base ▸ Nat.dvd_gcd hg1 hg3) (Nat.one_dvd _)
  have hgcd_eq : Nat.gcd (orderOf a * n) s.val = Nat.gcd n s.val := by
    apply Nat.dvd_antisymm
    · have hcop_g : Nat.Coprime (Nat.gcd (orderOf a * n) s.val) (orderOf a) :=
        hcop_t_s.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
      exact Nat.dvd_gcd (hcop_g.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
    · exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)
  have hstep1 :
      ((cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) (-2)) =
          cyclotomicCoset4 (orderOf a * n) s) ↔
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ orderOf (4 : ZMod (orderOf a * n)) ∧
          (4 : ZMod (orderOf a * n)) ^ j * s = (-2 : ZMod (orderOf a * n)) * s := by
    rw [image_negTwo_cyclotomicCoset4 hn a s, cyclotomicCoset4_def, cyclotomicCoset4_def]
    constructor
    · intro heq
      have hmem : (-2 : ZMod (orderOf a * n)) * s ∈
          ZMod.cyclotomicCoset (orderOf a * n) 4 s := by
        rw [← heq]
        exact ZMod.self_mem_cyclotomicCoset _ _ _
      obtain ⟨k, hk⟩ := (ZMod.mem_cyclotomicCoset).mp hmem
      set r := orderOf (4 : ZMod (orderOf a * n))
      have h4r : ((4 : ℕ) : ZMod (orderOf a * n)) ^ r = 1 := pow_orderOf_eq_one _
      by_cases hmod : k % r = 0
      · refine ⟨r, hr_pos, le_rfl, ?_⟩
        have hkr : r ∣ k := Nat.dvd_of_mod_eq_zero hmod
        obtain ⟨q, rfl⟩ := hkr
        rw [pow_mul, h4r, one_pow, mul_one] at hk
        have h4r_raw : (4 : ZMod (orderOf a * n)) ^ r = 1 := by simpa using h4r
        rw [h4r_raw, one_mul, hk]
      · refine ⟨k % r, Nat.pos_of_ne_zero hmod, Nat.le_of_lt (Nat.mod_lt k hr_pos), ?_⟩
        have hmod_pow : ((4 : ℕ) : ZMod (orderOf a * n)) ^ (k % r) =
            ((4 : ℕ) : ZMod (orderOf a * n)) ^ k :=
          pow_mod_orderOf _ _
        have hmod_pow_raw : (4 : ZMod (orderOf a * n)) ^ (k % r) =
            (4 : ZMod (orderOf a * n)) ^ k := by simpa using hmod_pow
        have hk_raw : (-2 : ZMod (orderOf a * n)) * s =
            s * (4 : ZMod (orderOf a * n)) ^ k := by simpa using hk
        calc
          (4 : ZMod (orderOf a * n)) ^ (k % r) * s =
              s * (4 : ZMod (orderOf a * n)) ^ k := by rw [hmod_pow_raw]; ring
          _ = (-2 : ZMod (orderOf a * n)) * s := hk_raw.symm
    · rintro ⟨j, _, _, hj⟩
      apply ZMod.cyclotomicCoset_eq_of_mem hcop4
      rw [ZMod.mem_cyclotomicCoset]
      refine ⟨j, ?_⟩
      norm_num at hj ⊢
      rw [← hj]
      ring
  rw [hstep1]
  refine exists_congr fun j ↦ and_congr_right fun hj1 ↦ and_congr_right fun _ ↦ ?_
  have h4j_eq : (4 : ZMod (orderOf a * n)) ^ j * s = (-2 : ZMod (orderOf a * n)) * s ↔
      ((2 * (2 ^ (2 * j - 1) + 1) : ℕ) : ZMod (orderOf a * n)) *
        (s.val : ZMod (orderOf a * n)) = 0 := by
    rw [ZMod.natCast_zmod_val]
    have hexp : 2 * (2 ^ (2 * j - 1) + 1) = 4 ^ j + 2 := by
      have h2j : 2 * j = (2 * j - 1) + 1 := by omega
      calc
        2 * (2 ^ (2 * j - 1) + 1) = 2 ^ ((2 * j - 1) + 1) + 2 := by ring
        _ = 2 ^ (2 * j) + 2 := by rw [← h2j]
        _ = (2 ^ 2) ^ j + 2 := by rw [pow_mul]
        _ = 4 ^ j + 2 := by norm_num
    rw [hexp, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
    constructor
    · intro h
      calc
        ((4 : ZMod (orderOf a * n)) ^ j + 2) * s =
            (4 : ZMod (orderOf a * n)) ^ j * s + 2 * s := add_mul _ _ _
        _ = (-2 : ZMod (orderOf a * n)) * s + 2 * s := by rw [h]
        _ = 0 := by ring
    · intro h
      calc
        (4 : ZMod (orderOf a * n)) ^ j * s =
            ((4 : ZMod (orderOf a * n)) ^ j + 2) * s - 2 * s := by ring
        _ = 0 - 2 * s := by rw [h]
        _ = (-2 : ZMod (orderOf a * n)) * s := by ring
  rw [h4j_eq, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  rw [mul_assoc 2, hcop2.symm.dvd_mul_left]
  have hm_pos : 0 < Nat.gcd (orderOf a * n) s.val :=
    Nat.gcd_pos_of_pos_left _ hmul_ne.pos
  have hdiv_t : (orderOf a * n) / Nat.gcd n s.val = orderOf a * (n / Nat.gcd n s.val) :=
    Nat.mul_div_assoc (orderOf a) (Nat.gcd_dvd_left n s.val)
  rw [← hdiv_t, ← hgcd_eq]
  have hcop_red : Nat.Coprime ((orderOf a * n) / Nat.gcd (orderOf a * n) s.val)
      (s.val / Nat.gcd (orderOf a * n) s.val) :=
    Nat.coprime_div_gcd_div_gcd hm_pos
  constructor
  · intro hdvd
    have hdvd1 : ((orderOf a * n) / Nat.gcd (orderOf a * n) s.val) ∣
        (2 ^ (2 * j - 1) + 1) * (s.val / Nat.gcd (orderOf a * n) s.val) := by
      refine Nat.dvd_of_mul_dvd_mul_right hm_pos ?_
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
        Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
      exact hdvd
    exact hcop_red.dvd_of_dvd_mul_right hdvd1
  · intro hdvd
    have hdvd1 : ((orderOf a * n) / Nat.gcd (orderOf a * n) s.val) *
        Nat.gcd (orderOf a * n) s.val ∣
        (2 ^ (2 * j - 1) + 1) * (s.val / Nat.gcd (orderOf a * n) s.val) *
        Nat.gcd (orderOf a * n) s.val :=
      Nat.mul_dvd_mul_right (dvd_mul_of_dvd_left hdvd _) _
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)] at hdvd1

/-- **Lemma `\ref{L:1}`**: For odd `n` and `a ∈ 𝔽₄ˣ` of order `t`,
`t * n ∣ 2 ^ (2 * j - 1) + 1` for some `1 ≤ j ≤ orderOf (4 : ZMod (t * n))` if and only if
`μ_{-2}(Z(s)) = Z(s)` for every `s ∈ Ω_a`. -/
theorem exists_dvd_two_pow_odd_add_one_iff_forall_fix_coset {n : ℕ} (hn : Odd n) (a : GF4ˣ) :
    (∃ j : ℕ, 1 ≤ j ∧ j ≤ orderOf (4 : ZMod (orderOf a * n)) ∧
        (orderOf a * n) ∣ 2 ^ (2 * j - 1) + 1) ↔
      ∀ s ∈ omegaSet n (orderOf a),
        (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) (-2)) =
          cyclotomicCoset4 (orderOf a * n) s := by
  have hn_pos : 0 < n := hn.pos
  constructor
  · rintro ⟨j, hj1, hjr, hdvd⟩ s hs
    rw [fix_coset_negTwo_iff_dvd_two_pow_odd_add_one hn a hs]
    refine ⟨j, hj1, hjr, dvd_trans ?_ hdvd⟩
    exact Nat.mul_dvd_mul_left (orderOf a) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n s.val))
  · intro hall
    have h1_mem : (1 : ZMod (orderOf a * n)) ∈ omegaSet n (orderOf a) := by
      rw [omegaSet_def, Finset.mem_image]
      refine ⟨0, Finset.mem_range.mpr hn_pos, ?_⟩
      simp
    obtain ⟨j, hj1, hjr, hdvd⟩ :=
      (fix_coset_negTwo_iff_dvd_two_pow_odd_add_one hn a h1_mem).mp (hall 1 h1_mem)
    have hgcd1 : Nat.gcd n (1 : ZMod (orderOf a * n)).val = 1 := by
      rcases eq_or_ne (orderOf a * n) 1 with h1 | hne1
      · have hn1 : n = 1 := Nat.eq_one_of_mul_eq_one_left h1
        rw [hn1, Nat.gcd_one_left]
      · have hgt : 1 < orderOf a * n := by
          have hmul_ne_pos : 0 < orderOf a * n := (neZero_orderOf_mul hn_pos a).pos
          omega
        have : Fact (1 < orderOf a * n) := ⟨hgt⟩
        rw [ZMod.val_one, Nat.gcd_one_right]
    rw [hgcd1, Nat.div_one] at hdvd
    exact ⟨j, hj1, hjr, hdvd⟩

/-! ### Algorithm `\ref{A:Splitting}`: Existence of a splitting from non-fixed cosets -/

/-- **Algorithm `\ref{A:Splitting}`**: If `n` is odd and at least one `4`-cyclotomic coset in
`Ω_a` is not fixed by `μ_{-2}`, then there exists a splitting `(X, S₁, S₂)` of `Ω_a` given by
`μ_{-2}` whose fixed part `X` is the set of all `s ∈ Ω_a` with `μ_{-2}(Z(s)) = Z(s)`. -/
theorem exists_splitting_of_exists_not_fix_coset {n : ℕ} (hn : Odd n) (a : GF4ˣ)
    (hnot_fix : ∃ s ∈ omegaSet n (orderOf a),
      (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) (-2)) ≠
        cyclotomicCoset4 (orderOf a * n) s) :
    ∃ X S₁ S₂ : Finset (ZMod (orderOf a * n)),
      IsSplitting n a X S₁ S₂ (-2) ∧
      X = (omegaSet n (orderOf a)).filter (fun s ↦
        (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) (-2)) =
          cyclotomicCoset4 (orderOf a * n) s) := by
  classical
  have hn_pos : 0 < n := hn.pos
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn_pos a
  have hcop4 : Nat.Coprime 4 (orderOf a * n) := coprime_four_orderOf_mul hn a
  have hcop2 : Nat.Coprime 2 (orderOf a * n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff (by norm_num)] at hcop4
    exact hcop4
  have hinj2 := multiplier_negTwo_injective hn a
  let X := (omegaSet n (orderOf a)).filter (fun s ↦
    (cyclotomicCoset4 (orderOf a * n) s).image (multiplier (orderOf a * n) (-2)) =
      cyclotomicCoset4 (orderOf a * n) s)
  let U := omegaSet n (orderOf a) \ X
  have hU_props : ∀ u ∈ U,
      u ∈ omegaSet n (orderOf a) ∧
      (cyclotomicCoset4 (orderOf a * n) u).image (multiplier (orderOf a * n) (-2)) ≠
        cyclotomicCoset4 (orderOf a * n) u := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    refine ⟨hu.1, fun hfix ↦ hu.2 (Finset.mem_filter.mpr ⟨hu.1, hfix⟩)⟩
  have hpart : ∀ (m : ℕ) (V : Finset (ZMod (orderOf a * n))), V.card = m →
      V ⊆ U → IsCyclotomicUnion (orderOf a * n) V →
      V.image (multiplier (orderOf a * n) (-2)) ⊆ V →
      ∃ S₁ S₂ : Finset (ZMod (orderOf a * n)),
        IsCyclotomicUnion (orderOf a * n) S₁ ∧
        IsCyclotomicUnion (orderOf a * n) S₂ ∧
        S₁ ∪ S₂ = V ∧ Disjoint S₁ S₂ ∧
        S₁.image (multiplier (orderOf a * n) (-2)) = S₂ ∧
        S₂.image (multiplier (orderOf a * n) (-2)) = S₁ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro V hm hVU hV_union hV_neg2
      rcases V.eq_empty_or_nonempty with rfl | ⟨s, hsV⟩
      · exact ⟨∅, ∅, by simp [isCyclotomicUnion_def], by simp [isCyclotomicUnion_def],
          by simp, by simp, by simp, by simp⟩
      · let C₁ := cyclotomicCoset4 (orderOf a * n) s
        let C₂ := C₁.image (multiplier (orderOf a * n) (-2))
        have hC₁_sub : C₁ ⊆ V := hV_union s hsV
        have hC₂_sub : C₂ ⊆ V := (Finset.image_subset_image hC₁_sub).trans hV_neg2
        have hC₁_ne : C₁.Nonempty := ZMod.cyclotomicCoset_nonempty _ _ _
        have hC₁_union : IsCyclotomicUnion (orderOf a * n) C₁ := by
          intro x hx
          have heq := ZMod.cyclotomicCoset_eq_of_mem hcop4 hx
          dsimp only [C₁]
          rw [cyclotomicCoset4_def, cyclotomicCoset4_def, heq]
        have hC₂_union : IsCyclotomicUnion (orderOf a * n) C₂ :=
          image_negTwo_isCyclotomicUnion hn a hC₁_union
        have hC₁C₂_disj : Disjoint C₁ C₂ := by
          dsimp only [C₁, C₂]
          rw [image_negTwo_cyclotomicCoset4 hn a s, cyclotomicCoset4_def, cyclotomicCoset4_def]
          rcases ZMod.cyclotomicCoset_eq_or_disjoint hcop4 s
              ((-2 : ZMod (orderOf a * n)) * s) with heq | hdisj
          · exfalso
            apply (hU_props s (hVU hsV)).2
            rw [image_negTwo_cyclotomicCoset4 hn a s, cyclotomicCoset4_def,
              cyclotomicCoset4_def, heq]
          · exact hdisj
        let V' := V \ (C₁ ∪ C₂)
        have hV'_card : V'.card < m := by
          rw [← hm]
          exact Finset.card_lt_card
            (Finset.sdiff_ssubset (Finset.union_subset hC₁_sub hC₂_sub)
              (hC₁_ne.mono Finset.subset_union_left))
        have hV'_union : IsCyclotomicUnion (orderOf a * n) V' := by
          intro x hx y hy
          rw [Finset.mem_sdiff] at hx ⊢
          refine ⟨hV_union x hx.1 hy, fun hyC ↦ hx.2 ?_⟩
          have heq := ZMod.cyclotomicCoset_eq_of_mem hcop4 hy
          have hx_in_y : x ∈ cyclotomicCoset4 (orderOf a * n) y := by
            rw [cyclotomicCoset4_def, heq]
            exact ZMod.self_mem_cyclotomicCoset _ _ _
          rcases Finset.mem_union.mp hyC with hy1 | hy2
          · exact Finset.mem_union_left _ (hC₁_union y hy1 hx_in_y)
          · exact Finset.mem_union_right _ (hC₂_union y hy2 hx_in_y)
        have hV'_neg2 : V'.image (multiplier (orderOf a * n) (-2)) ⊆ V' := by
          intro y hy
          obtain ⟨x, hxV', rfl⟩ := Finset.mem_image.mp hy
          rw [Finset.mem_sdiff] at hxV' ⊢
          refine ⟨hV_neg2 (Finset.mem_image_of_mem _ hxV'.1), fun hyC ↦ hxV'.2 ?_⟩
          rcases Finset.mem_union.mp hyC with hy1 | hy2
          · have hx_in : multiplier (orderOf a * n) (-2)
                (multiplier (orderOf a * n) (-2) x) ∈ C₂ :=
              Finset.mem_image_of_mem _ hy1
            have h4x : multiplier (orderOf a * n) (-2) (multiplier (orderOf a * n) (-2) x) =
                (4 : ZMod (orderOf a * n)) ^ 1 * x := by
              rw [multiplier_apply, multiplier_apply]; push_cast; ring
            rw [h4x] at hx_in
            have heq : cyclotomicCoset4 (orderOf a * n) ((4 : ZMod (orderOf a * n)) ^ 1 * x) =
                cyclotomicCoset4 (orderOf a * n) x := by
              rw [cyclotomicCoset4_def, cyclotomicCoset4_def]
              exact ZMod.cyclotomicCoset_eq_of_mem hcop4
                ((ZMod.mem_cyclotomicCoset).mpr ⟨1, mul_comm _ _⟩)
            have hx_mem : x ∈ cyclotomicCoset4 (orderOf a * n)
                ((4 : ZMod (orderOf a * n)) ^ 1 * x) := by
              rw [heq, cyclotomicCoset4_def]
              exact ZMod.self_mem_cyclotomicCoset _ _ _
            exact Finset.mem_union_right _ (hC₂_union _ hx_in hx_mem)
          · have hx_in : multiplier (orderOf a * n) (-2)
                (multiplier (orderOf a * n) (-2) x) ∈ C₂.image (multiplier (orderOf a * n) (-2)) :=
              Finset.mem_image_of_mem _ hy2
            rw [image_negTwo_image_negTwo_cyclotomicCoset4 hn a s] at hx_in
            have h4x : multiplier (orderOf a * n) (-2) (multiplier (orderOf a * n) (-2) x) =
                (4 : ZMod (orderOf a * n)) ^ 1 * x := by
              rw [multiplier_apply, multiplier_apply]; push_cast; ring
            rw [h4x] at hx_in
            have heq : cyclotomicCoset4 (orderOf a * n) ((4 : ZMod (orderOf a * n)) ^ 1 * x) =
                cyclotomicCoset4 (orderOf a * n) x := by
              rw [cyclotomicCoset4_def, cyclotomicCoset4_def]
              exact ZMod.cyclotomicCoset_eq_of_mem hcop4
                ((ZMod.mem_cyclotomicCoset).mpr ⟨1, mul_comm _ _⟩)
            have hx_mem : x ∈ cyclotomicCoset4 (orderOf a * n)
                ((4 : ZMod (orderOf a * n)) ^ 1 * x) := by
              rw [heq, cyclotomicCoset4_def]
              exact ZMod.self_mem_cyclotomicCoset _ _ _
            exact Finset.mem_union_left _ (hC₁_union _ hx_in hx_mem)
        obtain ⟨S₁', S₂', hS₁'_u, hS₂'_u, hunion', hdisj', hmap₁', hmap₂'⟩ :=
          ih V'.card hV'_card V' rfl (Finset.sdiff_subset.trans hVU) hV'_union hV'_neg2
        refine ⟨C₁ ∪ S₁', C₂ ∪ S₂', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact (hC₁_union x hx1).trans Finset.subset_union_left
          · exact (hS₁'_u x hx2).trans Finset.subset_union_right
        · intro x hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact (hC₂_union x hx1).trans Finset.subset_union_left
          · exact (hS₂'_u x hx2).trans Finset.subset_union_right
        · calc
            (C₁ ∪ S₁') ∪ (C₂ ∪ S₂') = (C₁ ∪ C₂) ∪ (S₁' ∪ S₂') := by
              ext x; simp only [Finset.mem_union]; tauto
            _ = (C₁ ∪ C₂) ∪ V' := by rw [hunion']
            _ = V := Finset.union_sdiff_of_subset (Finset.union_subset hC₁_sub hC₂_sub)
        · rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          have hS₁'_V' : S₁' ⊆ V' := hunion' ▸ Finset.subset_union_left
          have hS₂'_V' : S₂' ⊆ V' := hunion' ▸ Finset.subset_union_right
          refine ⟨⟨hC₁C₂_disj, ?_⟩, ⟨?_, hdisj'⟩⟩
          · rw [Finset.disjoint_left]
            intro x hxC₁ hxS₂'
            exact (Finset.mem_sdiff.mp (hS₂'_V' hxS₂')).2 (Finset.mem_union_left _ hxC₁)
          · rw [Finset.disjoint_left]
            intro x hxS₁' hxC₂
            exact (Finset.mem_sdiff.mp (hS₁'_V' hxS₁')).2 (Finset.mem_union_right _ hxC₂)
        · rw [Finset.image_union, hmap₁']
        · rw [Finset.image_union, image_negTwo_image_negTwo_cyclotomicCoset4 hn a s, hmap₂']
  have hU_union : IsCyclotomicUnion (orderOf a * n) U := by
    intro u hu y hy
    rw [Finset.mem_sdiff] at hu ⊢
    refine ⟨cyclotomicCoset4_subset_omegaSet hn_pos a hu.1 hy, fun hyX ↦ hu.2 ?_⟩
    have heq := ZMod.cyclotomicCoset_eq_of_mem hcop4 hy
    have hcos_eq : cyclotomicCoset4 (orderOf a * n) y = cyclotomicCoset4 (orderOf a * n) u := by
      rw [cyclotomicCoset4_def, cyclotomicCoset4_def, heq]
    refine Finset.mem_filter.mpr ⟨hu.1, ?_⟩
    rw [← hcos_eq]
    exact (Finset.mem_filter.mp hyX).2
  have hU_neg2 : U.image (multiplier (orderOf a * n) (-2)) ⊆ U := by
    intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_sdiff] at hu ⊢
    have hyO : multiplier (orderOf a * n) (-2) u ∈ omegaSet n (orderOf a) := by
      rw [multiplier_apply]; push_cast
      exact neg_two_mul_mem_omegaSet hn_pos a hu.1
    refine ⟨hyO, fun hyX ↦ hu.2 ?_⟩
    refine Finset.mem_filter.mpr ⟨hu.1, ?_⟩
    have hfix := (Finset.mem_filter.mp hyX).2
    rw [multiplier_apply] at hfix; push_cast at hfix
    rw [← image_negTwo_cyclotomicCoset4 hn a u] at hfix
    have hback := congrArg (fun S ↦ S.image (multiplier (orderOf a * n) (-2))) hfix
    rwa [image_negTwo_image_negTwo_cyclotomicCoset4 hn a u] at hback
  obtain ⟨S₁, S₂, hS₁_u, hS₂_u, hunion, hdisj, hmap₁, hmap₂⟩ :=
    hpart U.card U rfl Finset.Subset.rfl hU_union hU_neg2
  obtain ⟨s₀, hs₀O, hs₀_not⟩ := hnot_fix
  have hs₀U : s₀ ∈ U := Finset.mem_sdiff.mpr ⟨hs₀O, fun h ↦ hs₀_not (Finset.mem_filter.mp h).2⟩
  have hU_ne : U.Nonempty := ⟨s₀, hs₀U⟩
  have hS₁_ne : S₁.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [h0, Finset.image_empty] at hmap₁
    rw [h0, ← hmap₁, Finset.union_empty] at hunion
    exact hU_ne.ne_empty hunion.symm
  have hX_union : IsCyclotomicUnion (orderOf a * n) X := by
    intro x hx y hy
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨cyclotomicCoset4_subset_omegaSet hn_pos a hx.1 hy, ?_⟩
    have heq := ZMod.cyclotomicCoset_eq_of_mem hcop4 hy
    have hcos_eq : cyclotomicCoset4 (orderOf a * n) y = cyclotomicCoset4 (orderOf a * n) x := by
      rw [cyclotomicCoset4_def, cyclotomicCoset4_def, heq]
    rw [hcos_eq]
    exact hx.2
  have hX_S₁S₂ : X ∪ S₁ ∪ S₂ = omegaSet n (orderOf a) := by
    rw [Finset.union_assoc, hunion]
    exact Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have hX_ne : X.Nonempty := by
    rw [← Finset.card_pos]
    have hS₂_card : S₂.card = S₁.card := by
      rw [← hmap₁, Finset.card_image_of_injective S₁ hinj2]
    have hU_card : U.card = 2 * S₁.card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hS₂_card]; ring
    have hX_card : X.card + U.card = n := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ _), card_omegaSet hn_pos a]
    obtain ⟨k, hk⟩ := hn
    omega
  refine ⟨X, S₁, S₂, ?_, rfl⟩
  have h1 : ((-2 : ℤ)).natAbs = 2 := rfl
  exact
    { coprime_mul := by rw [Int.gcd, h1]; exact hcop2
      isUnion_X := hX_union
      isUnion_S₁ := hS₁_u
      isUnion_S₂ := hS₂_u
      union_eq := hX_S₁S₂
      nonempty_X := hX_ne
      nonempty_S₁ := hS₁_ne
      nonempty_S₂ := hmap₁ ▸ hS₁_ne.image _
      disjoint_XS₁ := Finset.disjoint_left.mpr fun x hxX hxS₁ ↦
        (Finset.mem_sdiff.mp (hunion ▸ Finset.mem_union_left _ hxS₁)).2 hxX
      disjoint_XS₂ := Finset.disjoint_left.mpr fun x hxX hxS₂ ↦
        (Finset.mem_sdiff.mp (hunion ▸ Finset.mem_union_right _ hxS₂)).2 hxX
      disjoint_S₁S₂ := hdisj
      map_S₁ := hmap₁
      map_S₂ := hmap₂
      fix_coset := fun s hsX ↦ (Finset.mem_filter.mp hsX).2 }


end Papers.arxiv_2312_06504
