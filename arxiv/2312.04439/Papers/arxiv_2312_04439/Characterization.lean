module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, Weihao Yan, "On power
   monoids and their automorphisms", arXiv:2312.04439, https://arxiv.org/abs/2312.04439, DOI:
   https://doi.org/10.1016/j.jcta.2024.105961. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2312_04439.Reversion

import PaperLib.Combinatorics.Additive.NathansonStructure
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characterization of Automorphisms, Fixed Points, and Reversal (`arXiv:2312.04439`)

This module formalizes Section 2 (`sect_2.tex:49–197`) of Salvatore Tringali and Weihao Yan,
*On Power Monoids and their Automorphisms* (`arXiv:2312.04439`), on `ReducedFinAddPowerMonoid ℕ`:

1. **Lemma `lem:FTAC-decomposition` (`ftac_decomposition`)**: if `A ∈ 𝒫_{fin,0}(ℕ)` and
   `{0, max A} ⊆ B ⊆ A`, then `(k + 1) • A = k • A + B` for all sufficiently large `k : ℕ`,
   deduced from Nathanson's stabilization theorem
   (`Finset.eventually_succ_nsmul_eq_add_pair_max_nat`).
2. **Lemma `lem:2-element-sets-to-2-elements-sets` (`aut_pair_exists_pos`, `aut_ncard_eq_two`)**:
   every automorphism of `𝒫_{fin,0}(ℕ)` maps `2`-element sets to `2`-element sets.
3. **Lemma `lem:endos` (`endo_add_nsmul_pair_one`, `natMax_endo`)**: for any endomorphism `f`,
   `f(X) + k • f({0, 1}) = (k + max X) • f({0, 1})` for `k ≥ max X`, and
   `max f(X) = max X * max f({0, 1})`.
4. **Theorem `thm:characterization` (`endo_aut_tfae`)**: equivalence of `(a)` `f` is injective and
   `f({0, 1}) = {0, 1}`, `(b)` `f` is surjective, and `(c)` `f` is an automorphism.
5. **Corollary `cor:fixed-pts` (`natMax_aut`, `aut_natIcc`, `aut_pair`, `aut_zeroTwoThree`)**:
   automorphisms preserve `max X`, fix `{0, k}` and `⟦0, k⟧`, and map `{0, 2, 3}` to either
   `{0, 1, 3}` or `{0, 2, 3}`.
6. **Lemma `lem:reversion` (`reversal`, `reversal_involutive`)**: the reversal
   `f*(X) := max X - f(X)` of an automorphism `f` is an automorphism (`f.trans reversion`).

## Main declarations

* `Papers.«arxiv-2312.04439».ftac_decomposition`
* `Papers.«arxiv-2312.04439».aut_pair_exists_pos`, `Papers.«arxiv-2312.04439».aut_ncard_eq_two`
* `Papers.«arxiv-2312.04439».endo_add_nsmul_pair_one`, `Papers.«arxiv-2312.04439».natMax_endo`
* `Papers.«arxiv-2312.04439».endo_aut_tfae`,
  `Papers.«arxiv-2312.04439».endo_injective_and_map_pair_one_iff_surjective`,
  `Papers.«arxiv-2312.04439».endo_surjective_iff_aut`,
  `Papers.«arxiv-2312.04439».endo_injective_and_map_pair_one_iff_aut`
* `Papers.«arxiv-2312.04439».natMax_aut`, `Papers.«arxiv-2312.04439».aut_natIcc`,
  `Papers.«arxiv-2312.04439».aut_pair`, `Papers.«arxiv-2312.04439».aut_zeroTwoThree`,
  `Papers.«arxiv-2312.04439».aut_zeroOneThree_of_fix_zeroTwoThree`
* `Papers.«arxiv-2312.04439».reversal`, `Papers.«arxiv-2312.04439».mem_reversal`,
  `Papers.«arxiv-2312.04439».reversal_involutive`

## Source correspondence (`arXiv:2312.04439`)

* `sect_2.tex:49–64` (`\label{lem:FTAC-decomposition}`): `ftac_decomposition`.
* `sect_2.tex:66–80` (`\label{lem:2-element-sets-to-2-elements-sets}`):
  `aut_pair_exists_pos`, `aut_ncard_eq_two`.
* `sect_2.tex:82–111` (`\label{lem:endos}`): `endo_add_nsmul_pair_one`, `natMax_endo`.
* `sect_2.tex:116–144` (`\label{thm:characterization}`): `endo_aut_tfae`,
  `endo_injective_and_map_pair_one_iff_surjective`, `endo_surjective_iff_aut`,
  `endo_injective_and_map_pair_one_iff_aut`.
* `sect_2.tex:146–178` (`\label{cor:fixed-pts}`): `natMax_aut`, `aut_pair`, `aut_natIcc`,
  `aut_zeroTwoThree`.
* `sect_2.tex:180–197` (`\label{lem:reversion}`): `reversal`, `mem_reversal`,
  `reversal_involutive`.

## Formalization notes

* Proof equation `equ:involutive-behavior` (`sect_2.tex:193–195`) writes `f*(f*(X)) = f(X)`, which
  fails for `f = reversion` (`f* = id`) on `{0, 1, 3}`. See `Errata.lean` for the counterexample
  and the sharp repaired identity `reversion (reversal f X) = f X`.
-/

@[expose] public section

namespace Papers.arxiv_2312_04439

open ReducedFinAddPowerMonoid
open scoped Pointwise

/-! ### 1. FTAC decomposition and 2-element sets (`lem:FTAC-decomposition`, `lem:2-element-sets`) -/

section StructureAndPairs

/-- **Lemma `lem:FTAC-decomposition`**: if `A ∈ 𝒫_{fin,0}(ℕ)` and `{0, max A} ⊆ B ⊆ A`, then
`(k + 1) • A = k • A + B` for all sufficiently large `k : ℕ` (`sect_2.tex:49–64`). -/
theorem ftac_decomposition {A B : ReducedFinAddPowerMonoid ℕ}
    (hmax : pair (natMax A) ≤ B) (hBA : B ≤ A) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, (k + 1) • A = k • A + B := by
  obtain ⟨k₀, hk₀⟩ :=
    Finset.eventually_succ_nsmul_eq_add_pair_max_nat (zero_mem_toFinset A)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hA_step : (k + 1) • A = k • A + pair (natMax A) := by
    apply toFinset_injective
    rw [toFinset_nsmul, toFinset_add, toFinset_nsmul, toFinset_pair, natMax_def]
    exact hk₀ k hk
  apply le_antisymm
  · rw [hA_step]
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
    exact mem_add.mpr ⟨u, hu, v, hmax hv, rfl⟩
  · rw [succ_nsmul]
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
    exact mem_add.mpr ⟨u, hu, v, hBA hv, rfl⟩

/-- **Lemma `lem:2-element-sets-to-2-elements-sets`**: any automorphism of `𝒫_{fin,0}(ℕ)` maps
any `2`-element set `{0, a}` (`a > 0`) to a `2`-element set `{0, b}` (`b > 0`)
(`sect_2.tex:66–80`). -/
theorem aut_pair_exists_pos (φ : AddAut (ReducedFinAddPowerMonoid ℕ)) {a : ℕ} (ha : 0 < a) :
    ∃ b : ℕ, 0 < b ∧ φ (pair a) = pair b := by
  set B := φ (pair a)
  set b := natMax B
  have hB0 : B ≠ 0 := by
    intro h0
    have heq : pair a = 0 := φ.injective (h0.trans (map_zero φ).symm)
    have h0a := pair_eq_zero_iff.mp heq
    omega
  have hb_pos : 0 < b := natMax_pos_iff.mpr hB0
  have hpair_le : pair b ≤ B := fun _ hx ↦ by
    rcases mem_pair_iff.mp hx with rfl | rfl
    · exact B.zero_mem
    · exact natMax_mem B
  obtain ⟨k, hk⟩ := ftac_decomposition (A := B) (B := pair b) (le_refl (pair b)) hpair_le
  have hstep : (k + 1) • B = k • B + pair b := hk k le_rfl
  set A := φ.symm (pair b)
  have hA_eq : (k + 1) • pair a = k • pair a + A := by
    apply φ.injective
    rw [map_add, map_nsmul, map_nsmul, AddEquiv.apply_symm_apply]
    exact hstep
  have hA_le : A ≤ (k + 1) • pair a := fun z hz ↦
    hA_eq ▸ mem_add.mpr ⟨0, (k • pair a).zero_mem, z, hz, zero_add z⟩
  have hA_max : natMax A = a := by
    have hmax_eq : natMax ((k + 1) • pair a) = natMax (k • pair a + A) := congrArg natMax hA_eq
    rw [natMax_nsmul, natMax_add, natMax_nsmul, natMax_pair, Nat.add_one_mul] at hmax_eq
    omega
  have hA_mem : ∀ x ∈ A, x = 0 ∨ x = a := by
    intro x hx
    have hxk : x ∈ (k + 1) • pair a := hA_le hx
    have hx_le : x ≤ a := hA_max ▸ le_natMax hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · have hxa : a ≤ x := by
        rw [← mem_toFinset, toFinset_nsmul, toFinset_pair] at hxk
        have hdiv_all : ∀ m z : ℕ, z ∈ m • ({0, a} : Finset ℕ) → a ∣ z := by
          intro m
          induction m with
          | zero =>
            intro z hz
            rw [zero_nsmul, Finset.mem_zero] at hz
            rw [hz]
            exact dvd_zero a
          | succ m ih =>
            intro z hz
            rw [succ_nsmul, Finset.mem_add] at hz
            obtain ⟨u, hu, v, hv, rfl⟩ := hz
            have hdu : a ∣ u := ih u hu
            have hdv : a ∣ v := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl <;> [exact dvd_zero a; exact dvd_rfl]
            exact Nat.dvd_add hdu hdv
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) (hdiv_all (k + 1) x hxk)
      exact Or.inr (le_antisymm hx_le hxa)
  have hA_eq_pair : A = pair a := by
    ext x
    rw [mem_pair_iff]
    exact ⟨hA_mem x, by rintro (rfl | rfl); exacts [A.zero_mem, hA_max ▸ natMax_mem A]⟩
  have hB_eq : B = pair b := by
    calc B = φ (pair a) := rfl
      _ = φ A := by rw [hA_eq_pair]
      _ = pair b := φ.apply_symm_apply (pair b)
  exact ⟨b, hb_pos, hB_eq⟩

/-- **Lemma `lem:2-element-sets-to-2-elements-sets`**: any automorphism of `𝒫_{fin,0}(ℕ)` preserves
cardinality-`2` sets (`sect_2.tex:66–80`). -/
theorem aut_ncard_eq_two (φ : AddAut (ReducedFinAddPowerMonoid ℕ))
    {X : ReducedFinAddPowerMonoid ℕ} (hX : (X : Set ℕ).ncard = 2) :
    (φ X : Set ℕ).ncard = 2 := by
  obtain ⟨a, ha0, rfl⟩ := ncard_eq_two_iff.mp hX
  have ha : 0 < a := Nat.pos_of_ne_zero ha0
  obtain ⟨b, hb, hφ⟩ := aut_pair_exists_pos φ ha
  rw [hφ]
  exact ncard_pair (Nat.ne_of_gt hb)

end StructureAndPairs

/-! ### 2. Endomorphisms, characterization theorem, fixed points, and reversal -/

section CharacterizationAndFixedPoints

/-- **Lemma `lem:endos(i)`**: for any endomorphism `f` of `𝒫_{fin,0}(ℕ)` and `k ≥ max X`,
`f X + k • f {0, 1} = (k + max X) • f {0, 1}` (`sect_2.tex:85`). -/
theorem endo_add_nsmul_pair_one (f : ReducedFinAddPowerMonoid ℕ →+ ReducedFinAddPowerMonoid ℕ)
    (X : ReducedFinAddPowerMonoid ℕ) {k : ℕ} (hk : natMax X ≤ k) :
    f X + k • f (pair 1) = (k + natMax X) • f (pair 1) := by
  have hset : X + k • pair 1 = (k + natMax X) • pair 1 := by
    rw [nsmul_pair_one, nsmul_pair_one]
    ext z
    simp only [mem_add, mem_natIcc]
    constructor
    · rintro ⟨x, hx, t, ht, rfl⟩
      have hx_le := le_natMax hx
      omega
    · intro hz
      by_cases hzk : z ≤ k
      · exact ⟨0, X.zero_mem, z, hzk, zero_add z⟩
      · exact ⟨natMax X, natMax_mem X, z - natMax X, by omega, by omega⟩
  calc f X + k • f (pair 1) = f (X + k • pair 1) := by rw [map_add, map_nsmul]
    _ = f ((k + natMax X) • pair 1) := by rw [hset]
    _ = (k + natMax X) • f (pair 1) := map_nsmul f _ _

/-- **Lemma `lem:endos(ii)`**: for any endomorphism `f` of `𝒫_{fin,0}(ℕ)` and `X`,
`max f(X) = max X * max f({0, 1})` (`sect_2.tex:86`). -/
theorem natMax_endo (f : ReducedFinAddPowerMonoid ℕ →+ ReducedFinAddPowerMonoid ℕ)
    (X : ReducedFinAddPowerMonoid ℕ) :
    natMax (f X) = natMax X * natMax (f (pair 1)) := by
  have h := congrArg natMax (endo_add_nsmul_pair_one f X (le_refl (natMax X)))
  rw [natMax_add, natMax_nsmul, natMax_nsmul, Nat.add_mul] at h
  omega

private def boundedFamily (k : ℕ) : Type :=
  {A : ReducedFinAddPowerMonoid ℕ // A ≤ natIcc k ∧ k ∈ A}

private instance instFiniteBoundedFamily (k : ℕ) : Finite (boundedFamily k) := by
  let g : boundedFamily k → {S : Finset ℕ // S ∈ (Finset.Icc 0 k).powerset} :=
    fun p ↦ ⟨toFinset p.1, Finset.mem_powerset.mpr fun x hx ↦
      (toFinset_natIcc k) ▸ mem_toFinset.mpr (p.2.1 (mem_toFinset.mp hx))⟩
  refine Finite.of_injective g ?_
  intro p q hpq
  exact Subtype.ext (toFinset_injective (congrArg Subtype.val hpq))

private lemma mem_bounded_of_natMax_eq {X : ReducedFinAddPowerMonoid ℕ} {k : ℕ}
    (h : natMax X = k) : X ≤ natIcc k ∧ k ∈ X :=
  ⟨fun _ hz ↦ mem_natIcc.mpr ((le_natMax hz).trans_eq h), h ▸ natMax_mem X⟩

/-- **Theorem `thm:characterization`**: for an endomorphism `f` of `𝒫_{fin,0}(ℕ)`, the following
are equivalent: (a) `f` is injective and `f {0, 1} = {0, 1}`; (b) `f` is surjective;
(c) `f` is an automorphism (`sect_2.tex:116–144`). -/
theorem endo_aut_tfae (f : ReducedFinAddPowerMonoid ℕ →+ ReducedFinAddPowerMonoid ℕ) :
    List.TFAE [Function.Injective f ∧ f (pair 1) = pair 1,
      Function.Surjective f,
      ∃ φ : AddAut (ReducedFinAddPowerMonoid ℕ), φ.toAddMonoidHom = f] := by
  tfae_have 3 → 2 := by
    rintro ⟨φ, rfl⟩
    exact φ.surjective
  tfae_have 2 → 1 := by
    intro hsurj
    obtain ⟨A₁, hA₁⟩ := hsurj (pair 1)
    have hmax1 : 1 = natMax A₁ * natMax (f (pair 1)) := by
      have := congrArg natMax hA₁
      rw [natMax_endo, natMax_pair] at this
      exact this.symm
    have hfp1_max : natMax (f (pair 1)) = 1 := Nat.eq_one_of_mul_eq_one_left hmax1.symm
    have hfp1_mem1 : (1 : ℕ) ∈ f (pair 1) := by
      have hmem := natMax_mem (f (pair 1))
      rwa [hfp1_max] at hmem
    have hfp1 : f (pair 1) = pair 1 := by
      ext x
      simp only [mem_pair_iff]
      constructor
      · intro hx
        have hx_le := le_natMax hx
        rw [hfp1_max] at hx_le
        exact Nat.le_one_iff_eq_zero_or_eq_one.mp hx_le
      · rintro (rfl | rfl)
        · exact (f (pair 1)).zero_mem
        · exact hfp1_mem1
    refine ⟨?_, hfp1⟩
    intro X Y hXY
    set k := natMax (f X)
    have hXk : natMax X = k := by
      have := natMax_endo f X
      rw [hfp1, natMax_pair, mul_one] at this
      exact this.symm
    have hYk : natMax Y = k := by
      have := natMax_endo f Y
      rw [← hXY, hfp1, natMax_pair, mul_one] at this
      exact this.symm
    let fk : boundedFamily k → boundedFamily k := fun A ↦
      ⟨f A.1, mem_bounded_of_natMax_eq (by
        rw [natMax_endo, hfp1, natMax_pair, mul_one]
        exact le_antisymm (natMax_le_iff.mpr fun z hz ↦ mem_natIcc.mp (A.2.1 hz))
          (le_natMax A.2.2))⟩
    have hfk_surj : Function.Surjective fk := by
      rintro ⟨B, hBle, hkB⟩
      obtain ⟨A, hAB⟩ := hsurj B
      have hBmax : natMax B = k :=
        le_antisymm (natMax_le_iff.mpr fun z hz ↦ mem_natIcc.mp (hBle hz)) (le_natMax hkB)
      have hAmax : natMax A = k := by
        have := natMax_endo f A
        rw [hfp1, natMax_pair, mul_one, hAB, hBmax] at this
        exact this.symm
      exact ⟨⟨A, mem_bounded_of_natMax_eq hAmax⟩, Subtype.ext hAB⟩
    have hfk_inj : Function.Injective fk := Finite.injective_iff_surjective.mpr hfk_surj
    let Xk : boundedFamily k := ⟨X, mem_bounded_of_natMax_eq hXk⟩
    let Yk : boundedFamily k := ⟨Y, mem_bounded_of_natMax_eq hYk⟩
    exact congrArg Subtype.val (hfk_inj (Subtype.ext hXY : fk Xk = fk Yk))
  tfae_have 1 → 2 := by
    rintro ⟨hinj, hfp1⟩ Y
    set k := natMax Y
    let fk : boundedFamily k → boundedFamily k := fun A ↦
      ⟨f A.1, mem_bounded_of_natMax_eq (by
        rw [natMax_endo, hfp1, natMax_pair, mul_one]
        exact le_antisymm (natMax_le_iff.mpr fun z hz ↦ mem_natIcc.mp (A.2.1 hz))
          (le_natMax A.2.2))⟩
    have hfk_inj : Function.Injective fk := fun A B hAB ↦
      Subtype.ext (hinj (congrArg Subtype.val hAB))
    have hfk_surj : Function.Surjective fk := Finite.injective_iff_surjective.mp hfk_inj
    obtain ⟨X, hX⟩ := hfk_surj ⟨Y, le_natIcc_natMax Y, natMax_mem Y⟩
    exact ⟨X.1, congrArg Subtype.val hX⟩
  tfae_have 1 → 3 := by
    intro h1
    have hsurj : Function.Surjective f := tfae_1_to_2 h1
    exact ⟨AddEquiv.ofBijective f ⟨h1.1, hsurj⟩, rfl⟩
  tfae_finish

lemma endo_injective_and_map_pair_one_iff_surjective
    (f : ReducedFinAddPowerMonoid ℕ →+ ReducedFinAddPowerMonoid ℕ) :
    (Function.Injective f ∧ f (pair 1) = pair 1) ↔ Function.Surjective f :=
  (endo_aut_tfae f).out 1 2

lemma endo_surjective_iff_aut
    (f : ReducedFinAddPowerMonoid ℕ →+ ReducedFinAddPowerMonoid ℕ) :
    Function.Surjective f ↔ ∃ φ : AddAut (ReducedFinAddPowerMonoid ℕ), φ.toAddMonoidHom = f :=
  (endo_aut_tfae f).out 2 3

lemma endo_injective_and_map_pair_one_iff_aut
    (f : ReducedFinAddPowerMonoid ℕ →+ ReducedFinAddPowerMonoid ℕ) :
    (Function.Injective f ∧ f (pair 1) = pair 1) ↔
      ∃ φ : AddAut (ReducedFinAddPowerMonoid ℕ), φ.toAddMonoidHom = f :=
  (endo_aut_tfae f).out 1 3

/-- **Corollary `cor:fixed-pts(i)`**: every automorphism of `𝒫_{fin,0}(ℕ)` preserves `natMax`
(`sect_2.tex:151`). -/
theorem natMax_aut (f : AddAut (ReducedFinAddPowerMonoid ℕ))
    (X : ReducedFinAddPowerMonoid ℕ) : natMax (f X) = natMax X := by
  have h1 : f (pair 1) = pair 1 :=
    ((endo_injective_and_map_pair_one_iff_aut f.toAddMonoidHom).mpr ⟨f, rfl⟩).2
  simpa [h1] using natMax_endo f.toAddMonoidHom X

/-- **Corollary `cor:fixed-pts(ii)`** (interval part): every automorphism of `𝒫_{fin,0}(ℕ)` fixes
`⟦0, k⟧` for all `k : ℕ` (`sect_2.tex:153`). -/
theorem aut_natIcc (f : AddAut (ReducedFinAddPowerMonoid ℕ)) (k : ℕ) :
    f (natIcc k) = natIcc k := by
  have h1 : f (pair 1) = pair 1 :=
    ((endo_injective_and_map_pair_one_iff_aut f.toAddMonoidHom).mpr ⟨f, rfl⟩).2
  rw [← nsmul_pair_one k, map_nsmul, h1]

/-- **Corollary `cor:fixed-pts(ii)`** (pair part): every automorphism of `𝒫_{fin,0}(ℕ)` fixes
`{0, k}` for all `k : ℕ` (`sect_2.tex:153`). -/
theorem aut_pair (f : AddAut (ReducedFinAddPowerMonoid ℕ)) (k : ℕ) :
    f (pair k) = pair k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨b, _, hb⟩ := aut_pair_exists_pos f hk
    have hmax := natMax_aut f (pair k)
    rw [hb, natMax_pair, natMax_pair] at hmax
    rw [hb, hmax]

private lemma eq_zeroOneThree_or_zeroTwoThree_of_mem_bounded
    {Y : ReducedFinAddPowerMonoid ℕ} (hY_le : ∀ x ∈ Y, x ≤ 3)
    (hY_0 : (0 : ℕ) ∈ Y) (hY_3 : (3 : ℕ) ∈ Y)
    (hne_pair : Y ≠ pair 3) (hne_Icc : Y ≠ natIcc 3) :
    Y = zeroOneThree ∨ Y = zeroTwoThree := by
  by_cases h1 : (1 : ℕ) ∈ Y
  · have h2 : (2 : ℕ) ∉ Y := by
      intro h2
      apply hne_Icc
      ext x
      simp only [mem_natIcc]
      refine ⟨fun hx ↦ hY_le x hx, fun hx ↦ ?_⟩
      have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> assumption
    left
    ext x
    simp only [mem_zeroOneThree]
    constructor
    · intro hx
      have hx_le := hY_le x hx
      have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact False.elim (h2 hx)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) <;> assumption
  · have h2 : (2 : ℕ) ∈ Y := by
      by_contra h2
      apply hne_pair
      ext x
      simp only [mem_pair_iff]
      constructor
      · intro hx
        have hx_le := hY_le x hx
        have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (h1 hx)
        · exact False.elim (h2 hx)
        · exact Or.inr rfl
      · rintro (rfl | rfl) <;> assumption
    right
    ext x
    simp only [mem_zeroTwoThree]
    constructor
    · intro hx
      have hx_le := hY_le x hx
      have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact False.elim (h1 hx)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) <;> assumption

/-- **Corollary `cor:fixed-pts(iii)`**: every automorphism of `𝒫_{fin,0}(ℕ)` maps `{0, 2, 3}` to
either `{0, 1, 3}` or `{0, 2, 3}` (`sect_2.tex:155`). -/
theorem aut_zeroTwoThree (f : AddAut (ReducedFinAddPowerMonoid ℕ)) :
    f zeroTwoThree = zeroOneThree ∨ f zeroTwoThree = zeroTwoThree := by
  set Y := f zeroTwoThree
  have h023_max : natMax zeroTwoThree = 3 := by
    apply le_antisymm
    · exact natMax_le_iff.mpr fun x hx ↦ by simp only [mem_zeroTwoThree] at hx; omega
    · exact le_natMax (mem_zeroTwoThree.mpr (Or.inr (Or.inr rfl)))
  have hY_max : natMax Y = 3 := (natMax_aut f zeroTwoThree).trans h023_max
  have hne_pair : Y ≠ pair 3 := by
    intro hEq
    have hinv : zeroTwoThree = pair 3 := f.injective (hEq.trans (aut_pair f 3).symm)
    have h2 : (2 : ℕ) ∈ pair 3 := hinv ▸ mem_zeroTwoThree.mpr (Or.inr (Or.inl rfl))
    simp at h2
  have hne_Icc : Y ≠ natIcc 3 := by
    intro hEq
    have hinv : zeroTwoThree = natIcc 3 := f.injective (hEq.trans (aut_natIcc f 3).symm)
    have h1 : (1 : ℕ) ∈ zeroTwoThree := hinv ▸ mem_natIcc.mpr (by decide)
    simp at h1
  exact eq_zeroOneThree_or_zeroTwoThree_of_mem_bounded
    (fun x hx ↦ hY_max ▸ le_natMax hx) Y.zero_mem (hY_max ▸ natMax_mem Y) hne_pair hne_Icc

/-- Auxiliary corollary: if an automorphism fixes `{0, 2, 3}`, then it also fixes `{0, 1, 3}`. -/
theorem aut_zeroOneThree_of_fix_zeroTwoThree (f : AddAut (ReducedFinAddPowerMonoid ℕ))
    (hf : f zeroTwoThree = zeroTwoThree) : f zeroOneThree = zeroOneThree := by
  have h013_max : natMax zeroOneThree = 3 := by
    apply le_antisymm
    · exact natMax_le_iff.mpr fun x hx ↦ by simp only [mem_zeroOneThree] at hx; omega
    · exact le_natMax (mem_zeroOneThree.mpr (Or.inr (Or.inr rfl)))
  set Y := f zeroOneThree
  have hY_max : natMax Y = 3 := (natMax_aut f zeroOneThree).trans h013_max
  have hne_pair : Y ≠ pair 3 := by
    intro hEq
    have hinv : zeroOneThree = pair 3 := f.injective (hEq.trans (aut_pair f 3).symm)
    have h1 : (1 : ℕ) ∈ pair 3 := hinv ▸ mem_zeroOneThree.mpr (Or.inr (Or.inl rfl))
    simp at h1
  have hne_Icc : Y ≠ natIcc 3 := by
    intro hEq
    have hinv : zeroOneThree = natIcc 3 := f.injective (hEq.trans (aut_natIcc f 3).symm)
    have h2 : (2 : ℕ) ∈ zeroOneThree := hinv ▸ mem_natIcc.mpr (by decide)
    simp at h2
  rcases eq_zeroOneThree_or_zeroTwoThree_of_mem_bounded
      (fun x hx ↦ hY_max ▸ le_natMax hx) Y.zero_mem (hY_max ▸ natMax_mem Y)
      hne_pair hne_Icc with h1 | h2
  · exact h1
  · exact False.elim (zeroOneThree_ne_zeroTwoThree (f.injective (h2.trans hf.symm)))

/-- **Lemma `lem:reversion`**: the reversal `f*(X) := max X - f(X)` of an automorphism `f` of
`𝒫_{fin,0}(ℕ)` is itself an automorphism (`sect_2.tex:180–197`). Defined directly as
`f.trans reversion`. -/
noncomputable def reversal (f : AddAut (ReducedFinAddPowerMonoid ℕ)) :
    AddAut (ReducedFinAddPowerMonoid ℕ) :=
  f.trans reversion

/-- Definitional unfolding of `reversal`. -/
lemma reversal_def (f : AddAut (ReducedFinAddPowerMonoid ℕ)) :
    reversal f = f.trans reversion := rfl

@[simp, grind =]
lemma reversal_apply (f : AddAut (ReducedFinAddPowerMonoid ℕ))
    (X : ReducedFinAddPowerMonoid ℕ) :
    reversal f X = reversion (f X) := rfl

lemma mem_reversal (f : AddAut (ReducedFinAddPowerMonoid ℕ))
    (X : ReducedFinAddPowerMonoid ℕ) {y : ℕ} :
    y ∈ reversal f X ↔ ∃ x ∈ f X, natMax X - x = y := by
  rw [reversal_apply, mem_reversion, natMax_aut f X]

@[simp, grind =]
lemma reversal_involutive (f : AddAut (ReducedFinAddPowerMonoid ℕ)) :
    reversal (reversal f) = f := by
  ext X x
  change x ∈ reversion (reversion (f X)) ↔ x ∈ f X
  rw [reversion_reversion]

end CharacterizationAndFixedPoints

end Papers.arxiv_2312_04439
