module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danielle Bowerman, Nicholas Fleece, Matt
   Insall, "Introducing n-Magic Groups and Characterizing 3-Magic Finitely Generated Abelian
   Groups", arXiv:2308.01858 (v1), https://arxiv.org/abs/2308.01858v1
   (DOI: 10.32037/agta-2025-014). Original paper copyright (c) 2023 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2308_01858.EvenObstructions
public import Papers.arxiv_2308_01858.PrimePowerFamilies

import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.FinCases

/-!
# Sylow `2`-Subgroup Exponent Decompositions and Abelian `2`-Group Classification

This module formalizes the Sylow `2`-subgroup exponent representation
`C₂^{α₁} × C_{2²}^{α₂} × ⋯ × C_{2ˡ}^{αₗ}` for finite abelian groups and establishes the
complete classification of `3`-magic finite abelian `2`-groups (Theorem 3.1(2)(a)) from
Danielle Bowerman, Nicholas Fleece, and Matt Insall, *Introducing `n`-Magic Groups and
Characterizing `3`-Magic Finitely Generated Abelian Groups* (`arXiv:2308.01858v1`).

## Main declarations

* `IsSylowTwoExponents`, `isSylowTwoExponents_def`: predicate expressing that a Sylow
  `2`-subgroup of `G` has primary cyclic decomposition
  `∏ i : Fin l, C_{2 ^ (i + 1)} ^ (α (i + 1))` with `α i = 0` for `i = 0` or `l < i`.
* `exists_sylowTwoExponents`: existence of a Sylow `2`-subgroup exponent decomposition for every
  finite abelian group.
* `isMagic_three_iff_of_isPGroup_two`: classification of `3`-magic finite abelian `2`-groups
  (Theorem 3.1(2)(a)).

## Source correspondence

* Theorem 3.1(2) setup and case (2)(a): `IsSylowTwoExponents`,
  `exists_sylowTwoExponents`, `isMagic_three_iff_of_isPGroup_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_01858

/-! ### Sylow `2`-subgroup exponent decompositions -/

/-- `IsSylowTwoExponents G l α` asserts that `α i = 0` outside `{1, …, l}` and that `G` admits a
Sylow `2`-subgroup multiplicatively equivalent to
`∏ i : Fin l, C_{2 ^ (i + 1)} ^ (α (i + 1))`. -/
def IsSylowTwoExponents (G : Type*) [Group G] (l : ℕ) (α : ℕ → ℕ) : Prop :=
  (∀ i : ℕ, (i = 0 ∨ l < i) → α i = 0) ∧
  ∃ P : Sylow 2 G,
    Nonempty ((P : Type _) ≃*
      ∀ i : Fin l, Fin (α (i.val + 1)) → Multiplicative (ZMod (2 ^ (i.val + 1))))

theorem isSylowTwoExponents_def (G : Type*) [Group G] (l : ℕ) (α : ℕ → ℕ) :
    IsSylowTwoExponents G l α ↔
      (∀ i : ℕ, (i = 0 ∨ l < i) → α i = 0) ∧
      ∃ P : Sylow 2 G,
        Nonempty ((P : Type _) ≃*
          ∀ i : Fin l, Fin (α (i.val + 1)) → Multiplicative (ZMod (2 ^ (i.val + 1)))) := by
  rfl

private def multZModCast {m n : ℕ} (h : m = n) :
    Multiplicative (ZMod m) ≃* Multiplicative (ZMod n) :=
  h ▸ MulEquiv.refl _

private theorem multZModCast_symm_apply {m n : ℕ} (h : m = n)
    (x : Multiplicative (ZMod m)) :
    multZModCast h.symm (multZModCast h x) = x := by
  cases h
  rfl

private theorem multZModCast_apply_symm {m n : ℕ} (h : m = n)
    (y : Multiplicative (ZMod n)) :
    multZModCast h (multZModCast h.symm y) = y := by
  cases h
  rfl

private theorem multZModCast_heq {m n : ℕ} (h : m = n)
    (x : Multiplicative (ZMod m)) :
    HEq (multZModCast h x) x := by
  cases h
  rfl

private def piFinPiMulEquiv (l : ℕ) (α : ℕ → ℕ) :
    (∀ i : Fin l, Fin (α (i.val + 1)) → Multiplicative (ZMod (2 ^ (i.val + 1)))) ≃*
      (∀ p : Σ i : Fin l, Fin (α (i.val + 1)), Multiplicative (ZMod (2 ^ (p.1.val + 1)))) where
  toFun f p := f p.1 p.2
  invFun g i j := g ⟨i, j⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def piEquivOfSigma {ι : Type*} (l : ℕ) (α : ℕ → ℕ) (e : ι → ℕ)
    (σ : (Σ i : Fin l, Fin (α (i.val + 1))) ≃ ι)
    (hσ : ∀ p : Σ i : Fin l, Fin (α (i.val + 1)), e (σ p) = p.1.val + 1) :
    (∀ j : ι, Multiplicative (ZMod (2 ^ (e j)))) ≃*
      (∀ p : Σ i : Fin l, Fin (α (i.val + 1)), Multiplicative (ZMod (2 ^ (p.1.val + 1)))) where
  toFun f p := multZModCast (congrArg (2 ^ ·) (hσ p)) (f (σ p))
  invFun g j :=
    multZModCast
      (congrArg (2 ^ ·) ((hσ (σ.symm j)).symm.trans (congrArg e (σ.apply_symm_apply j))))
      (g (σ.symm j))
  left_inv f := by
    funext j
    dsimp
    apply eq_of_heq
    refine (multZModCast_heq _ _).trans ((multZModCast_heq _ _).trans ?_)
    have hj : σ (σ.symm j) = j := σ.apply_symm_apply j
    generalize hk : σ (σ.symm j) = k at hj ⊢
    cases hj
    rfl
  right_inv g := by
    funext p
    dsimp
    apply eq_of_heq
    refine (multZModCast_heq _ _).trans ((multZModCast_heq _ _).trans ?_)
    have hp : σ.symm (σ p) = p := σ.symm_apply_apply p
    generalize hq : σ.symm (σ p) = q at hp ⊢
    cases hp
    rfl
  map_mul' f₁ f₂ := by
    funext p
    exact map_mul (multZModCast (congrArg (2 ^ ·) (hσ p))) (f₁ (σ p)) (f₂ (σ p))

/-- Every finite abelian group admits a Sylow `2`-subgroup exponent decomposition
`IsSylowTwoExponents G l α`. -/
theorem exists_sylowTwoExponents (G : Type*) [CommGroup G] [Finite G] :
    ∃ (l : ℕ) (α : ℕ → ℕ), IsSylowTwoExponents G l α := by
  classical
  let P : Sylow 2 G := Classical.arbitrary (Sylow 2 G)
  obtain ⟨ι, hι, p, hp, e, he, ⟨ψ⟩⟩ := exists_mulEquiv_pi_primePow (P : Type _)
  have hp2 : ∀ j : ι, p j = 2 := by
    intro j
    have hne : NeZero (p j ^ e j) := ⟨pow_ne_zero _ (hp j).ne_zero⟩
    let x : ∀ k : ι, Multiplicative (ZMod (p k ^ e k)) :=
      fun k ↦ if h : k = j then h ▸ Multiplicative.ofAdd 1 else 1
    obtain ⟨m, hm⟩ := P.isPGroup (ψ.symm x)
    have hxm : ψ ((ψ.symm x) ^ (2 ^ m)) = 1 := by
      rw [hm, map_one]
    rw [map_pow, ψ.apply_symm_apply] at hxm
    have hxj : (Multiplicative.ofAdd (1 : ZMod (p j ^ e j))) ^ (2 ^ m) = 1 := by
      have := congrFun hxm j
      simpa [x] using this
    have hadd : ((2 ^ m : ℕ) : ZMod (p j ^ e j)) = 0 := by
      have := congrArg Multiplicative.toAdd hxj
      simpa using this
    rw [ZMod.natCast_eq_zero_iff] at hadd
    have hdvd2 : p j ∣ 2 ^ m :=
      (dvd_pow_self (p j) (by have := he j; omega)).trans hadd
    have hdvd_two : p j ∣ 2 := (hp j).dvd_of_dvd_pow hdvd2
    have hle : p j ≤ 2 := Nat.le_of_dvd (by decide) hdvd_two
    have hge : 2 ≤ p j := (hp j).two_le
    omega
  let l : ℕ := Finset.univ.sup e
  let α : ℕ → ℕ := fun m ↦
    if m = 0 then 0 else Finset.card (Finset.univ.filter fun j : ι ↦ e j = m)
  refine ⟨l, α, ?_, P, ⟨?_⟩⟩
  · intro m hm
    dsimp [α]
    split_ifs with hm0
    · rfl
    · rcases hm with rfl | hgt
      · exact absurd rfl hm0
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        have hle : e j ≤ l := Finset.le_sup (Finset.mem_univ j)
        omega
  · have hα_card : ∀ i : Fin l, α (i.val + 1) = Fintype.card {j : ι // e j = i.val + 1} := by
      intro i
      simp [α, Fintype.card_subtype]
    let eqv : ∀ i : Fin l, Fin (α (i.val + 1)) ≃ {j : ι // e j = i.val + 1} :=
      fun i ↦ (finCongr (hα_card i)).trans (Fintype.equivFin _).symm
    let σ : (Σ i : Fin l, Fin (α (i.val + 1))) ≃ ι :=
      { toFun := fun p ↦ (eqv p.1 p.2).1
        invFun := fun j ↦
          have hj1 : 1 ≤ e j := he j
          have hj2 : e j ≤ l := Finset.le_sup (Finset.mem_univ j)
          let idx : Fin l := ⟨e j - 1, Nat.sub_lt_left_of_lt_add hj1 (by omega)⟩
          ⟨idx, (eqv idx).symm ⟨j, (Nat.sub_add_cancel hj1).symm⟩⟩
        left_inv := fun ⟨i, k⟩ ↦ by
          have hk : e (eqv i k).1 = i.val + 1 := (eqv i k).2
          have hi_lt : i.val < l := i.isLt
          have hlt' : e (eqv i k).1 - 1 < l := by omega
          have hi : (⟨e (eqv i k).1 - 1, hlt'⟩ : Fin l) = i := Fin.ext (by dsimp; omega)
          dsimp
          have hheq : ∀ (idx : Fin l) (hidx : idx = i) (hmem : e (eqv i k).1 = idx.val + 1),
              HEq ((eqv idx).symm ⟨(eqv i k).1, hmem⟩) k := by
            intro idx hidx hmem
            subst idx
            have hsub : (⟨(eqv i k).1, hmem⟩ : {j : ι // e j = i.val + 1}) = eqv i k :=
              Subtype.ext rfl
            rw [hsub]
            exact heq_of_eq ((eqv i).symm_apply_apply k)
          exact Sigma.ext hi (hheq _ hi _)
        right_inv := fun j ↦ by
          dsimp
          exact congrArg Subtype.val ((eqv _).apply_symm_apply _) }
    have hσ : ∀ p : Σ i : Fin l, Fin (α (i.val + 1)), e (σ p) = p.1.val + 1 :=
      fun p ↦ (eqv p.1 p.2).2
    let ψ₂ : (∀ j : ι, Multiplicative (ZMod (p j ^ e j))) ≃*
        (∀ j : ι, Multiplicative (ZMod (2 ^ e j))) :=
      { toFun := fun f j ↦ multZModCast (by rw [hp2 j]) (f j)
        invFun := fun g j ↦ multZModCast (by rw [hp2 j]) (g j)
        left_inv := fun f ↦ by
          funext j
          exact multZModCast_symm_apply _ _
        right_inv := fun g ↦ by
          funext j
          exact multZModCast_apply_symm _ _
        map_mul' := fun f₁ f₂ ↦ by
          funext j
          exact map_mul (multZModCast (by rw [hp2 j])) (f₁ j) (f₂ j) }
    exact ψ.trans (ψ₂.trans ((piEquivOfSigma l α e σ hσ).trans (piFinPiMulEquiv l α).symm))

/-! ### Helper embeddings and `2`-group classification (Theorem 3.1(2)(a)) -/

private def piSingleHom {ι : Type*} [DecidableEq ι] (G : ι → Type*) [∀ i, Monoid (G i)]
    (i₀ : ι) : G i₀ →* ∀ i : ι, G i where
  toFun x i := if h : i = i₀ then h ▸ x else 1
  map_one' := by
    funext i
    dsimp
    split_ifs with h
    · subst h
      rfl
    · rfl
  map_mul' x y := by
    funext i
    dsimp
    split_ifs with h
    · subst h
      rfl
    · simp

private theorem piSingleHom_injective {ι : Type*} [DecidableEq ι] (G : ι → Type*)
    [∀ i, Monoid (G i)] (i₀ : ι) :
    Function.Injective (piSingleHom G i₀) := by
  intro x y hxy
  have := congrFun hxy i₀
  simpa [piSingleHom] using this

private theorem mult_zmod_sq_eq_one_of_eq_two {m : ℕ} (hm : m = 2)
    (z : Multiplicative (ZMod m)) : z ^ 2 = 1 := by
  subst hm
  apply Multiplicative.toAdd.injective
  have h2 : ∀ a : ZMod 2, 2 • a = 0 := by decide
  simpa using h2 z.toAdd

private theorem mulEquiv_top_of_isPGroup_two {G : Type*} [CommGroup G]
    (hG : IsPGroup 2 G) (P : Sylow 2 G) :
    Nonempty (G ≃* (P : Type _)) := by
  have htop : IsPGroup 2 (⊤ : Subgroup G) := by
    rintro ⟨x, _⟩
    obtain ⟨k, hk⟩ := hG x
    exact ⟨k, Subtype.ext (by simpa using hk)⟩
  have hPtop : (P : Subgroup G) = ⊤ := top_le_iff.mp (htop.le_sylow_of_normal P)
  refine ⟨{
    toFun := fun g ↦ ⟨g, hPtop ▸ Subgroup.mem_top g⟩
    invFun := fun x ↦ x.1
    left_inv := fun _ ↦ rfl
    right_inv := fun x ↦ Subtype.ext rfl
    map_mul' := fun _ _ ↦ rfl
  }⟩

/-- Classification of `3`-magic abelian `2`-groups (Theorem 3.1(2)(a)). -/
theorem isMagic_three_iff_of_isPGroup_two {G : Type*} [CommGroup G]
    (hG : IsPGroup 2 G) {l : ℕ} {α : ℕ → ℕ} (hα : IsSylowTwoExponents G l α) :
    IsMagic G 3 ↔
      (∃ i : ℕ, 4 ≤ i ∧ α i ≠ 0) ∨
      (2 ≤ α 2 ∨ 2 ≤ α 3) ∨
      ((α 1 ≠ 0 ∨ α 2 = 1) ∧ α 3 = 1) := by
  classical
  obtain ⟨hα_zero, P, ⟨ψ⟩⟩ := hα
  obtain ⟨eTop⟩ := mulEquiv_top_of_isPGroup_two hG P
  let IdxPair := (i : Fin l) × Fin (α (i.val + 1))
  let F : IdxPair → Type := fun p ↦ Multiplicative (ZMod (2 ^ (p.1.val + 1)))
  have hGQ : G ≃* ∀ p : IdxPair, F p := eTop.trans (ψ.trans (piFinPiMulEquiv l α))
  rw [isMagic_iff_of_mulEquiv hGQ]
  constructor
  · intro hMagic
    by_cases h1 : ∃ i : ℕ, 4 ≤ i ∧ α i ≠ 0
    · exact Or.inl h1
    by_cases h2 : 2 ≤ α 2 ∨ 2 ≤ α 3
    · exact Or.inr (Or.inl h2)
    refine Or.inr (Or.inr ?_)
    have h4 : ∀ i : ℕ, 4 ≤ i → α i = 0 := by
      intro i hi
      by_contra hne
      exact h1 ⟨i, hi, hne⟩
    have hα2_le : α 2 ≤ 1 := by omega
    have hα3_le : α 3 ≤ 1 := by omega
    by_cases hα3 : α 3 = 0
    · exfalso
      by_cases hα2 : α 2 = 0
      · refine not_isMagic_three_of_sq_eq_one (fun f ↦ ?_) hMagic
        funext p
        have hp_lt : p.2.val < α (p.1.val + 1) := p.2.isLt
        have hp_idx : p.1.val + 1 = 1 := by
          have hge4 : p.1.val + 1 < 4 := by
            by_contra hge
            have hzero := h4 (p.1.val + 1) (by omega)
            omega
          have hne2 : p.1.val + 1 ≠ 2 := by
            intro h
            have hzero : α (p.1.val + 1) = 0 := by rw [h]; exact hα2
            omega
          have hne3 : p.1.val + 1 ≠ 3 := by
            intro h
            have hzero : α (p.1.val + 1) = 0 := by rw [h]; exact hα3
            omega
          omega
        exact mult_zmod_sq_eq_one_of_eq_two (by rw [hp_idx]; norm_num) (f p)
      · have hα2_eq : α 2 = 1 := by omega
        have hl2 : 2 ≤ l := by
          by_contra hlt
          have := hα_zero 2 (Or.inr (by omega))
          omega
        let e24 : (∀ p : IdxPair, F p) ≃*
            (Fin (α 1) → Multiplicative (ZMod 2)) × Multiplicative (ZMod 4) :=
          { toFun := fun f ↦
              (fun j ↦ multZModCast (by simp) (f ⟨⟨0, by omega⟩, j⟩),
               multZModCast (by simp) (f ⟨⟨1, by omega⟩, ⟨0, by dsimp; omega⟩⟩))
            invFun := fun q p ↦
              if h0 : p.1.val = 0 then
                multZModCast (by simp [h0]) (q.1 ⟨p.2.val, by simpa [h0] using p.2.isLt⟩)
              else
                have hp1 : p.1.val = 1 := by
                  have hp_lt := p.2.isLt
                  have hge4 : p.1.val + 1 < 4 := by
                    by_contra hge
                    have hzero := h4 (p.1.val + 1) (by omega)
                    omega
                  have hne3 : p.1.val + 1 ≠ 3 := by
                    intro h
                    have hzero : α (p.1.val + 1) = 0 := by rw [h]; exact hα3
                    omega
                  omega
                multZModCast (by simp [hp1]) q.2
            left_inv := fun f ↦ by
              funext ⟨⟨ival, hilt⟩, ⟨jval, hjlt⟩⟩
              dsimp at hjlt ⊢
              by_cases h0 : ival = 0
              · subst h0
                rw [dite_eq_left]
                · exact multZModCast_symm_apply _ _
                · rfl
              · have hi1 : ival = 1 := by
                  have hge4 : ival + 1 < 4 := by
                    by_contra hge
                    have hzero := h4 (ival + 1) (by omega)
                    omega
                  have hne3 : ival + 1 ≠ 3 := by
                    intro h
                    have hzero : α (ival + 1) = 0 := by rw [h]; exact hα3
                    omega
                  omega
                subst hi1
                norm_num at hjlt
                have hj0 : jval = 0 := by omega
                subst hj0
                rw [dite_eq_right]
                · exact multZModCast_symm_apply _ _
                · decide
            right_inv := fun ⟨g, z⟩ ↦ by
              refine Prod.ext (funext fun j ↦ ?_) ?_
              · dsimp
                exact multZModCast_apply_symm _ _
              · dsimp
                exact multZModCast_apply_symm _ _
            map_mul' := fun f₁ f₂ ↦ by
              refine Prod.ext (funext fun j ↦ ?_) ?_
              · exact map_mul (multZModCast _) _ _
              · exact map_mul (multZModCast _) _ _ }
        exact not_isMagic_three_pi_zmod_two_prod_zmod_four (α 1) (hMagic.of_mulEquiv e24)
    · have hα3_eq : α 3 = 1 := by omega
      refine ⟨?_, hα3_eq⟩
      by_contra hneither
      have hα1_eq : α 1 = 0 := by omega
      have hα2_eq : α 2 = 0 := by omega
      have hl3 : 3 ≤ l := by
        by_contra hlt
        have := hα_zero 3 (Or.inr (by omega))
        omega
      let e8 : (∀ p : IdxPair, F p) ≃* Multiplicative (ZMod 8) :=
        { toFun := fun f ↦ multZModCast (by simp) (f ⟨⟨2, by omega⟩, ⟨0, by dsimp; omega⟩⟩)
          invFun := fun z p ↦
            have hp2 : p.1.val = 2 := by
              have hp_lt := p.2.isLt
              have hge4 : p.1.val + 1 < 4 := by
                by_contra hge
                have hzero := h4 (p.1.val + 1) (by omega)
                omega
              have hne1 : p.1.val + 1 ≠ 1 := by
                intro h
                have hzero : α (p.1.val + 1) = 0 := by rw [h]; exact hα1_eq
                omega
              have hne2 : p.1.val + 1 ≠ 2 := by
                intro h
                have hzero : α (p.1.val + 1) = 0 := by rw [h]; exact hα2_eq
                omega
              omega
            multZModCast (by simp [hp2]) z
          left_inv := fun f ↦ by
            funext ⟨⟨ival, hilt⟩, ⟨jval, hjlt⟩⟩
            dsimp at hjlt ⊢
            have hi2 : ival = 2 := by
              have hge4 : ival + 1 < 4 := by
                by_contra hge
                have hzero := h4 (ival + 1) (by omega)
                omega
              have hne1 : ival + 1 ≠ 1 := by
                intro h
                have hzero : α (ival + 1) = 0 := by rw [h]; exact hα1_eq
                omega
              have hne2 : ival + 1 ≠ 2 := by
                intro h
                have hzero : α (ival + 1) = 0 := by rw [h]; exact hα2_eq
                omega
              omega
            subst hi2
            norm_num at hjlt
            have hj0 : jval = 0 := by omega
            subst hj0
            exact multZModCast_symm_apply _ _
          right_inv := fun z ↦ multZModCast_apply_symm _ _
          map_mul' := fun f₁ f₂ ↦ map_mul (multZModCast _) _ _ }
      exact ((isMagic_multiplicative_zmod_three_iff 8).not.mpr (by decide))
        (hMagic.of_mulEquiv e8)
  · rintro (⟨i, hi4, hαi⟩ | (hα2 | hα3) | ⟨h12, hα3⟩)
    · have hil : i ≤ l := by
        by_contra hlt
        exact hαi (hα_zero i (Or.inr (by omega)))
      have hα_pos : 0 < α ((⟨i - 1, by omega⟩ : Fin l).val + 1) := by
        dsimp
        rw [Nat.sub_add_cancel (by omega)]
        omega
      let p₀ : IdxPair := ⟨⟨i - 1, by omega⟩, ⟨0, hα_pos⟩⟩
      have h16 : 9 ≤ 2 ^ (p₀.1.val + 1) := by
        have hidx : p₀.1.val + 1 = i := by dsimp [p₀]; omega
        rw [hidx]
        have : 2 ^ 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi4
        omega
      have hne : NeZero (2 ^ (p₀.1.val + 1)) := ⟨pow_ne_zero _ (by decide)⟩
      exact ((isMagic_multiplicative_zmod_three_iff (2 ^ (p₀.1.val + 1))).mpr
        h16).of_injective_monoidHom (piSingleHom F p₀) (piSingleHom_injective F p₀)
    · have hl2 : 2 ≤ l := by
        by_contra hlt
        have := hα_zero 2 (Or.inr (by omega))
        omega
      let p₁ : IdxPair := ⟨⟨1, by omega⟩, ⟨0, by dsimp; omega⟩⟩
      let p₂ : IdxPair := ⟨⟨1, by omega⟩, ⟨1, by dsimp; omega⟩⟩
      have hpne : p₁ ≠ p₂ := fun h ↦ by
        have := congrArg (fun p : IdxPair ↦ p.2.val) h
        dsimp [p₁, p₂] at this
        omega
      have h44 : IsMagic (F p₁ × F p₂) 3 :=
        (isMagic_prod_self_multiplicative_zmod_three_iff 4).mpr (by decide)
      exact h44.of_injective_monoidHom (piProdTwoHom F hpne) (piProdTwoHom_injective F hpne)
    · have hl3 : 3 ≤ l := by
        by_contra hlt
        have := hα_zero 3 (Or.inr (by omega))
        omega
      let p₁ : IdxPair := ⟨⟨2, by omega⟩, ⟨0, by dsimp; omega⟩⟩
      let p₂ : IdxPair := ⟨⟨2, by omega⟩, ⟨1, by dsimp; omega⟩⟩
      have hpne : p₁ ≠ p₂ := fun h ↦ by
        have := congrArg (fun p : IdxPair ↦ p.2.val) h
        dsimp [p₁, p₂] at this
        omega
      have h88 : IsMagic (F p₁ × F p₂) 3 :=
        (isMagic_prod_self_multiplicative_zmod_three_iff 8).mpr (by decide)
      exact h88.of_injective_monoidHom (piProdTwoHom F hpne) (piProdTwoHom_injective F hpne)
    · have hl3 : 3 ≤ l := by
        by_contra hlt
        have := hα_zero 3 (Or.inr (by omega))
        omega
      let p₃ : IdxPair := ⟨⟨2, by omega⟩, ⟨0, by dsimp; omega⟩⟩
      rcases h12 with hα1 | hα2
      · have hl1 : 1 ≤ l := by omega
        let p₁ : IdxPair := ⟨⟨0, by omega⟩, ⟨0, by dsimp; omega⟩⟩
        have hpne : p₁ ≠ p₃ := fun h ↦ by
          have := congrArg (fun p : IdxPair ↦ p.1.val) h
          dsimp [p₁, p₃] at this
          omega
        have h28 : IsMagic (F p₁ × F p₃) 3 := isMagic_multiplicative_zmod_two_prod_eight_three
        exact h28.of_injective_monoidHom (piProdTwoHom F hpne) (piProdTwoHom_injective F hpne)
      · have hl2 : 2 ≤ l := by
          by_contra hlt
          have := hα_zero 2 (Or.inr (by omega))
          omega
        let p₂ : IdxPair := ⟨⟨1, by omega⟩, ⟨0, by dsimp; omega⟩⟩
        have hpne : p₂ ≠ p₃ := fun h ↦ by
          have := congrArg (fun p : IdxPair ↦ p.1.val) h
          dsimp [p₂, p₃] at this
          omega
        have h48 : IsMagic (F p₂ × F p₃) 3 := isMagic_multiplicative_zmod_four_prod_eight_three
        exact h48.of_injective_monoidHom (piProdTwoHom F hpne) (piProdTwoHom_injective F hpne)

end Papers.arxiv_2308_01858

end
