module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vassily Olegovich Manturov, Zheyan Wan,
   "The photography method: solving pentagon equation", arXiv:2305.11945,
   https://arxiv.org/abs/2305.11945, DOI: https://doi.org/10.1142/S0218216523500748. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11945.GammaGroup
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Coboundary Representation, Non-Triviality, and Representation Obstructions for `\Gamma_n^4`

This module formalizes the mod-2 simplicial coboundary representation of `\Gamma_n^4` and its
consequences for non-triviality and representation obstructions from Section 3 of *The photography
method: solving pentagon equation* (`arXiv:2305.11945`).

By mapping each generator `d_{(ijkl)}` to the permutation `toggleFaces {i, j, k, l}` acting on
mod-2 2-cochains `Finset (Fin n) → Bool` by toggling all four 3-element faces of `{i, j, k, l}`,
we obtain a well-defined group homomorphism `coboundaryRep n : Gamma4 n →* Equiv.Perm
(Finset (Fin n) → Bool)` showing that every generator `dQuad q` is non-identity (`dQuad_ne_one`)
and that `Nontrivial (Gamma4 n) ↔ 4 ≤ n`. Conversely, because every generator of `Gamma4 n` has
order dividing `2`, no group homomorphism `Gamma4 n →* G` can send a generator to an element whose
square is not `1` (`no_gamma4_hom_of_non_involutive`).

## Main declarations

- `toggleFaces`: involution on `Finset (Fin n) → Bool` toggling all 3-element subsets of `S`.
- `toggleFaces_sq`, `toggleFaces_comm`, `toggleFaces_pentagon`: group relations satisfied by
  `toggleFaces` on 4-element subsets.
- `coboundaryRep`, `coboundaryRep_dQuad`: the mod-2 simplicial coboundary representation of
  `Gamma4 n`.
- `dQuad_ne_one`, `nontrivial_gamma4`, `nontrivial_gamma4_iff`: non-triviality of `Gamma4 n`
  for `4 ≤ n`.
- `no_gamma4_hom_of_non_involutive`, `not_exists_gamma4_rep_with_non_involutive`,
  `not_exists_gamma4_hom_of_non_involutive_map`: obstruction to factoring non-involutive assignments
  through `Gamma4 n`.

## Source correspondence

- Definition `\ref{def-n-4}` and Section 3 (lines 743–765): `coboundaryRep`, `dQuad_ne_one`,
  `nontrivial_gamma4`, and `no_gamma4_hom_of_non_involutive`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2305_11945

@[expose] public section

section CoboundaryRepresentation

/-- Involution on `Finset (Fin n) → Bool` toggling values on all 3-element subsets of `S`. -/
def toggleFaces {n : ℕ} (S : Finset (Fin n)) : Equiv.Perm (Finset (Fin n) → Bool) where
  toFun c T := if T ⊆ S ∧ T.card = 3 then !(c T) else c T
  invFun c T := if T ⊆ S ∧ T.card = 3 then !(c T) else c T
  left_inv c := by
    funext T
    dsimp
    split_ifs <;> simp
  right_inv c := by
    funext T
    dsimp
    split_ifs <;> simp

/-- Pointwise evaluation of `toggleFaces S`. -/
@[simp]
theorem toggleFaces_apply {n : ℕ} (S : Finset (Fin n))
    (c : Finset (Fin n) → Bool) (T : Finset (Fin n)) :
    toggleFaces S c T = if T ⊆ S ∧ T.card = 3 then !(c T) else c T :=
  rfl

/-- `toggleFaces S` has order dividing `2` in `Equiv.Perm (Finset (Fin n) → Bool)`. -/
theorem toggleFaces_sq {n : ℕ} (S : Finset (Fin n)) :
    toggleFaces S ^ 2 = 1 := by
  rw [sq]
  ext c T
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, toggleFaces_apply, Equiv.Perm.coe_one, id_eq]
  split_ifs <;> simp

/-- `toggleFaces S₁` and `toggleFaces S₂` commute for any two subsets `S₁, S₂`. -/
theorem toggleFaces_comm {n : ℕ} (S₁ S₂ : Finset (Fin n)) :
    toggleFaces S₁ * toggleFaces S₂ = toggleFaces S₂ * toggleFaces S₁ := by
  ext c T
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, toggleFaces_apply]
  split_ifs <;> rfl

/-- Toggling a boolean value along five boolean flags whose `true` count is `2` returns the
original boolean value. -/
theorem bool_pentagon_flip (b₁ b₂ b₃ b₄ b₅ x : Bool)
    (hcount : [b₁, b₂, b₃, b₄, b₅].count true = 2) :
    (if b₁ then !(if b₂ then !(if b₃ then !(if b₄ then !(if b₅ then !x else x)
      else if b₅ then !x else x) else if b₄ then !(if b₅ then !x else x)
      else if b₅ then !x else x) else if b₃ then !(if b₄ then !(if b₅ then !x else x)
      else if b₅ then !x else x) else if b₄ then !(if b₅ then !x else x)
      else if b₅ then !x else x) else if b₂ then !(if b₃ then !(if b₄ then !(if b₅ then !x else x)
      else if b₅ then !x else x) else if b₄ then !(if b₅ then !x else x)
      else if b₅ then !x else x) else if b₃ then !(if b₄ then !(if b₅ then !x else x)
      else if b₅ then !x else x) else if b₄ then !(if b₅ then !x else x)
      else if b₅ then !x else x) = x := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> cases b₅ <;> cases x <;> simp_all

/-- Any two distinct elements `u ≠ v` in `{i, j, k, l, m}` match exactly two of the five
entries `[m, k, i, l, j]`. -/
theorem count_mem_two_subset_five {α : Type*} [DecidableEq α]
    {i j k l m u v : α}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (him : i ≠ m)
    (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m)
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
    (huv : u ≠ v)
    (hu : u ∈ ({i, j, k, l, m} : Finset α))
    (hv : v ∈ ({i, j, k, l, m} : Finset α)) :
    [decide (m = u ∨ m = v), decide (k = u ∨ k = v), decide (i = u ∨ i = v),
     decide (l = u ∨ l = v), decide (j = u ∨ j = v)].count true = 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    simp_all [eq_comm]

/-- The five 4-element subsets of a 5-element set satisfy the pentagon relation under
`toggleFaces`. -/
theorem toggleFaces_pentagon {n : ℕ} {i j k l m : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (him : i ≠ m)
    (hjk : j ≠ k) (hjl : j ≠ l) (hjm : j ≠ m)
    (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m) :
    toggleFaces {i, j, k, l} * toggleFaces {i, j, l, m} * toggleFaces {j, k, l, m} *
      toggleFaces {i, j, k, m} * toggleFaces {i, k, l, m} = 1 := by
  let U : Finset (Fin n) := {i, j, k, l, m}
  have hU_card : U.card = 5 := by
    have hi : i ∉ ({j, k, l, m} : Finset (Fin n)) := by simp [hij, hik, hil, him]
    have hj : j ∉ ({k, l, m} : Finset (Fin n)) := by simp [hjk, hjl, hjm]
    have hk : k ∉ ({l, m} : Finset (Fin n)) := by simp [hkl, hkm]
    have hl : l ∉ ({m} : Finset (Fin n)) := by simp [hlm]
    simp only [U]
    rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj,
      Finset.card_insert_of_notMem hk, Finset.card_insert_of_notMem hl, Finset.card_singleton]
  have hS1 : ({i, j, k, l} : Finset (Fin n)) = U.erase m := by
    ext x
    simp only [U, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxm : x = m
    · subst hxm
      simp [him.symm, hjm.symm, hkm.symm, hlm.symm]
    · simp [hxm]
  have hS2 : ({i, j, l, m} : Finset (Fin n)) = U.erase k := by
    ext x
    simp only [U, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxk : x = k
    · subst hxk
      simp [hik.symm, hjk.symm, hkl, hkm]
    · simp [hxk]
  have hS3 : ({j, k, l, m} : Finset (Fin n)) = U.erase i := by
    ext x
    simp only [U, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxi : x = i
    · subst hxi
      simp [hij, hik, hil, him]
    · simp [hxi]
  have hS4 : ({i, j, k, m} : Finset (Fin n)) = U.erase l := by
    ext x
    simp only [U, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxl : x = l
    · subst hxl
      simp [hil.symm, hjl.symm, hkl.symm, hlm]
    · simp [hxl]
  have hS5 : ({i, k, l, m} : Finset (Fin n)) = U.erase j := by
    ext x
    simp only [U, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxj : x = j
    · subst hxj
      simp [hij.symm, hjk, hjl, hjm]
    · simp [hxj]
  rw [hS1, hS2, hS3, hS4, hS5]
  ext c T
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, toggleFaces_apply, Equiv.Perm.coe_one, id_eq]
  by_cases hTU : T ⊆ U ∧ T.card = 3
  · obtain ⟨hsub, hcard3⟩ := hTU
    have hdiff_card : (U \ T).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, hU_card, hcard3]
    obtain ⟨u, v, huv, hdiff_eq⟩ := Finset.card_eq_two.mp hdiff_card
    have hu : u ∈ U := Finset.sdiff_subset (hdiff_eq ▸ Finset.mem_insert_self u {v})
    have hv : v ∈ U := Finset.sdiff_subset
      (hdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
    have hcond : ∀ x ∈ U, (T ⊆ U.erase x ∧ T.card = 3) ↔ (x = u ∨ x = v) := by
      intro x hxU
      rw [Finset.subset_erase]
      refine ⟨fun ⟨⟨_, hxT⟩, _⟩ => ?_, fun hxuv => ⟨⟨hsub, ?_⟩, hcard3⟩⟩
      · have hx_mem : x ∈ ({u, v} : Finset (Fin n)) :=
          hdiff_eq ▸ Finset.mem_sdiff.mpr ⟨hxU, hxT⟩
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hx_mem
      · have hx_mem : x ∈ U \ T := by
          rw [hdiff_eq, Finset.mem_insert, Finset.mem_singleton]
          exact hxuv
        exact (Finset.mem_sdiff.mp hx_mem).2
    have hcount := count_mem_two_subset_five hij hik hil him hjk hjl hjm hkl hkm hlm huv hu hv
    have hrew : ∀ (x : Fin n) (_ : x ∈ U) (y : Bool),
        (if T ⊆ U.erase x ∧ T.card = 3 then !y else y) =
          if decide (x = u ∨ x = v) then !y else y := by
      intro x hxU y
      by_cases hx : x = u ∨ x = v
      · have hx' : T ⊆ U.erase x ∧ T.card = 3 := (hcond x hxU).mpr hx
        simp [hx, hx']
      · have hx' : ¬ (T ⊆ U.erase x ∧ T.card = 3) := fun h => hx ((hcond x hxU).mp h)
        simp [hx, hx']
    rw [hrew m (by simp [U]), hrew k (by simp [U]), hrew i (by simp [U]),
      hrew l (by simp [U]), hrew j (by simp [U])]
    exact bool_pentagon_flip _ _ _ _ _ (c T) hcount
  · have hnot : ∀ x : Fin n, ¬ (T ⊆ U.erase x ∧ T.card = 3) := by
      intro x ⟨hsub, hcard3⟩
      exact hTU ⟨hsub.trans (Finset.erase_subset x U), hcard3⟩
    simp [hnot]

/-- The mod-2 simplicial coboundary representation of `Gamma4 n` acting on 2-cochains
`Finset (Fin n) → Bool` by toggling the values on the four 3-element faces of `q.support`. -/
def coboundaryRep (n : ℕ) : Gamma4 n →* Equiv.Perm (Finset (Fin n) → Bool) :=
  Gamma4.lift
    (fun q => toggleFaces q.support)
    (fun q => toggleFaces_sq q.support)
    (fun q r _ => toggleFaces_comm q.support r.support)
    (fun hij hik hil him hjk hjl hjm hkl hkm hlm =>
      toggleFaces_pentagon hij hik hil him hjk hjl hjm hkl hkm hlm)
    (fun q => congrArg toggleFaces q.support_symmKJIL)
    (fun q => congrArg toggleFaces q.support_symmILKJ)
    (fun q => congrArg toggleFaces q.support_symmKLIJ)
    (fun q => congrArg toggleFaces q.support_symmJKLI)
    (fun q => congrArg toggleFaces q.support_symmJILK)
    (fun q => congrArg toggleFaces q.support_symmLKJI)
    (fun q => congrArg toggleFaces q.support_symmLIJK)

/-- Action of `coboundaryRep n` on a canonical generator `dQuad q`. -/
@[simp]
theorem coboundaryRep_dQuad {n : ℕ} (q : DistinctQuad n) :
    coboundaryRep n (dQuad q) = toggleFaces q.support :=
  rfl

/-- Every canonical generator `dQuad q` in `Gamma4 n` is non-identity. -/
theorem dQuad_ne_one {n : ℕ} (q : DistinctQuad n) : dQuad q ≠ 1 := by
  intro h
  have hrep : coboundaryRep n (dQuad q) (fun _ => false) {q.i, q.j, q.k} =
      (1 : Equiv.Perm (Finset (Fin n) → Bool)) (fun _ => false) {q.i, q.j, q.k} := by
    rw [h, map_one]
  have hcard : ({q.i, q.j, q.k} : Finset (Fin n)).card = 3 := by
    have hi : q.i ∉ ({q.j, q.k} : Finset (Fin n)) := by simp [q.hij, q.hik]
    have hj : q.j ∉ ({q.k} : Finset (Fin n)) := by simp [q.hjk]
    rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj, Finset.card_singleton]
  simp [coboundaryRep_dQuad, toggleFaces_apply, hcard] at hrep

/-- For every `n ≥ 4`, the group `\Gamma_n^4` is non-trivial. -/
theorem nontrivial_gamma4 {n : ℕ} (hn : 4 ≤ n) : Nontrivial (Gamma4 n) :=
  ⟨⟨dQuad (DistinctQuad.stdQuad hn), 1, dQuad_ne_one _⟩⟩

/-- `\Gamma_n^4` is non-trivial if and only if `n ≥ 4`. -/
theorem nontrivial_gamma4_iff {n : ℕ} : Nontrivial (Gamma4 n) ↔ 4 ≤ n := by
  refine ⟨fun hnt => ?_, nontrivial_gamma4⟩
  by_contra hlt
  push Not at hlt
  have hsub : Subsingleton (Gamma4 n) := subsingleton_gamma4_of_lt_four hlt
  exact false_of_nontrivial_of_subsingleton (Gamma4 n)

/-- No group homomorphism `φ : Gamma4 n →* G` can send the standard generator `dQuad (stdQuad hn)`
to an element whose square is not `1`. -/
theorem no_gamma4_hom_of_non_involutive {n : ℕ} {G : Type*} [Group G]
    (hn : 4 ≤ n) (φ : Gamma4 n →* G) :
    ¬ (φ (dQuad (DistinctQuad.stdQuad hn)) ^ 2 ≠ 1) := by
  intro h
  apply h
  rw [← map_pow, dQuad_sq, map_one]

/-- For `4 ≤ n` and any group `G`, there exists no group homomorphism `φ : Gamma4 n →* G` with
`φ (dQuad (DistinctQuad.stdQuad hn)) ^ 2 ≠ 1`. -/
theorem not_exists_gamma4_rep_with_non_involutive {n : ℕ} (G : Type*) [Group G] (hn : 4 ≤ n) :
    ¬ ∃ φ : Gamma4 n →* G, φ (dQuad (DistinctQuad.stdQuad hn)) ^ 2 ≠ 1 := by
  rintro ⟨φ, hφ⟩
  exact no_gamma4_hom_of_non_involutive hn φ hφ

/-- Any assignment `f : DistinctQuad n → G` whose value at `DistinctQuad.stdQuad hn` is not
involutive (`f (stdQuad hn) ^ 2 ≠ 1`) cannot factor through a group homomorphism `Gamma4 n →* G`. -/
theorem not_exists_gamma4_hom_of_non_involutive_map {n : ℕ} {G : Type*} [Group G]
    (hn : 4 ≤ n) (f : DistinctQuad n → G) (hf : f (DistinctQuad.stdQuad hn) ^ 2 ≠ 1) :
    ¬ ∃ φ : Gamma4 n →* G, ∀ q : DistinctQuad n, φ (dQuad q) = f q := by
  rintro ⟨φ, hφ⟩
  apply no_gamma4_hom_of_non_involutive hn φ
  rw [hφ]
  exact hf

end CoboundaryRepresentation

end

end Papers.arxiv_2305_11945
