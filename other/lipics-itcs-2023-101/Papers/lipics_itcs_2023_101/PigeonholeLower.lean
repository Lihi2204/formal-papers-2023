module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Yolcu and Marijn J. H. Heule,
   "Exponential Separations Using Guarded Extension Variables", lipics-itcs-2023-101, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.101. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_101.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential Lower Bound for `PHP_n ∪ B⁻(PHP_n)` and `GER⁻` (Kullmann 1999)

Self-contained proof of Kullmann's exponential resolution lower bound for `PHP_n ∪ B⁻(PHP_n)`
(Theorem 2 / Lemma 9.4 of Kullmann 1999; used in Sections 5.1 and 7 of Yolcu and Heule,
*Exponential Separations Using Guarded Extension Variables*, LIPIcs ITCS 2023), together with
the resulting `GER⁻` lower bound on `PHP_n`.

Using Lemma 35, every clause in `B⁻(PHP_n)` contains either an onto-hole clause or a functional
clause; hence `PHP_n ∪ B⁻(PHP_n)` is subsumed by the onto-functional pigeonhole principle. We adapt
the Beame–Pitassi greedy matching restriction argument to resolution derivations from arbitrary
onto-functional PHP clauses (tracking only derived lines so the exponential size of `B⁻(PHP_n)`
does not enter the bound).

## Main definitions

* `PHPGrid`: the grid-indexed pigeonhole formula over `Fin (n + 1) × Fin n`.
* `IsOntoFPHPClause`, `OntoFPHPDeriv`: onto-functional PHP axioms and derivations from them.

## Main results

* `relabel_blockedSetMinus`, `resDerivNoWeak_pullback`: relabeling invariance of `B⁻(Γ)` and
  weakening-free resolution derivations.
* `kullmann_sizeRes_PHP_union_blocked`: `2 ^ (n / 24) ≤ sizeRes (PHP n ∪ blockedSetMinus (PHP n))`.
* `kullmann_sizeGERMinus_PHP`: `2 ^ (n / 24) ≤ sizeGERMinus (PHP n)` for all `n ≥ 1`.
-/

public section

namespace Papers.lipics_itcs_2023_101

open Cslib.Logic.PL Finset

/-! ### Relabeling Invariance of `B⁻(Γ)` and Weakening-Free Resolution -/

theorem Clause.relabel_injective {V W : Type*} [DecidableEq W] (f : V → W)
    (hf : Function.Injective f) : Function.Injective (Clause.relabel f hf) := by
  intro C₁ C₂ h
  ext ⟨v, b⟩
  have h1 := congrArg Clause.lits h
  have hmem : (f v, b) ∈ (C₁.relabel f hf).lits ↔ (f v, b) ∈ (C₂.relabel f hf).lits := by rw [h1]
  simp only [Clause.lits_relabel, Finset.mem_image] at hmem
  constructor
  · intro hv
    obtain ⟨⟨u, b'⟩, hu, hEq⟩ := hmem.1 ⟨(v, b), hv, rfl⟩
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hEq
    exact (hf hEq.1) ▸ hEq.2 ▸ hu
  · intro hv
    obtain ⟨⟨u, b'⟩, hu, hEq⟩ := hmem.2 ⟨(v, b), hv, rfl⟩
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hEq
    exact (hf hEq.1) ▸ hEq.2 ▸ hu

theorem Clause.vars_relabel {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V → W)
    (hf : Function.Injective f) (C : Clause V) :
    (C.relabel f hf).vars = C.vars.image f := by
  ext w
  simp only [Clause.mem_vars, Clause.lits_relabel, Finset.mem_image]
  constructor
  · rintro ⟨b, ⟨u, b'⟩, hu, hEq⟩
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hEq
    exact ⟨u, ⟨b', hu⟩, hEq.1⟩
  · rintro ⟨u, ⟨b, hu⟩, rfl⟩
    exact ⟨b, (u, b), hu, rfl⟩

private theorem isBlockedFor_cross_iff {V : Type*} [DecidableEq V] {Γ : CNF V} {p : Literal V}
    {C : Clause V} :
    IsBlockedFor Γ p C ↔
      p ∈ C.lits ∧ ∀ D ∈ Γ, litNeg p ∈ D.lits →
        ∃ l ∈ D.lits, l ≠ litNeg p ∧ litNeg l ∈ C.lits ∧ litNeg l ≠ p := by
  rw [lemma35_isBlockedFor_iff, PartialAssign.satisfiesCNF_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hsat D hD hnpD
    have hD' : D.erase (litNeg p) ∈ CNF.proj (litNeg p) Γ := CNF.mem_proj.2 ⟨D, hD, hnpD, rfl⟩
    obtain ⟨l, hlD, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 (hsat _ hD')
    have hnlC := (Clause.negAssign_satisfiesLit_iff (C.erase p) l).1 hsatl
    rw [Clause.lits_erase, Finset.mem_erase] at hlD hnlC
    exact ⟨l, hlD.2, hlD.1, hnlC.2, hnlC.1⟩
  · intro hall D' hD'
    obtain ⟨D, hD, hnpD, rfl⟩ := CNF.mem_proj.1 hD'
    obtain ⟨l, hlD, hlne, hnlC, hnlne⟩ := hall D hD hnpD
    refine PartialAssign.satisfiesClause_iff.2 ⟨l, ?_, ?_⟩
    · rw [Clause.lits_erase]; exact Finset.mem_erase.2 ⟨hlne, hlD⟩
    · rw [Clause.negAssign_satisfiesLit_iff, Clause.lits_erase]
      exact Finset.mem_erase.2 ⟨hnlne, hnlC⟩

theorem isBlockedFor_relabel_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (Γ : CNF V) (p : Literal V) (C : Clause V) :
    IsBlockedFor (CNF.relabel f hf Γ) (Prod.map f id p) (C.relabel f hf) ↔ IsBlockedFor Γ p C := by
  rw [isBlockedFor_cross_iff, isBlockedFor_cross_iff]
  have hmap_inj : Function.Injective (Prod.map f (id : Bool → Bool)) := by
    rintro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ h
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at h
    exact Prod.ext (hf h.1) h.2
  have hmap_neg : ∀ l : Literal V, litNeg (Prod.map f id l) = Prod.map f id (litNeg l) := by
    rintro ⟨v, b⟩; rfl
  constructor
  · rintro ⟨hp, hall⟩
    rw [Clause.lits_relabel, Finset.mem_image] at hp
    obtain ⟨p', hp', hpeq⟩ := hp
    have hpC : p ∈ C.lits := hmap_inj hpeq ▸ hp'
    refine ⟨hpC, fun D hD hnpD => ?_⟩
    have hD' : D.relabel f hf ∈ CNF.relabel f hf Γ := CNF.mem_relabel.2 ⟨D, hD, rfl⟩
    have hnpD' : litNeg (Prod.map f id p) ∈ (D.relabel f hf).lits := by
      rw [hmap_neg, Clause.lits_relabel]
      exact Finset.mem_image.2 ⟨litNeg p, hnpD, rfl⟩
    obtain ⟨l', hl'D, hl'ne, hnl'C, hnl'ne⟩ := hall _ hD' hnpD'
    rw [Clause.lits_relabel, Finset.mem_image] at hl'D
    obtain ⟨l, hlD, rfl⟩ := hl'D
    refine ⟨l, hlD, fun h => hl'ne (by rw [h, hmap_neg]), ?_, fun h => hnl'ne (by rw [hmap_neg, h])⟩
    rw [hmap_neg, Clause.lits_relabel, Finset.mem_image] at hnl'C
    obtain ⟨m, hmC, hmeq⟩ := hnl'C
    exact (hmap_inj hmeq) ▸ hmC
  · rintro ⟨hpC, hall⟩
    refine ⟨by rw [Clause.lits_relabel]; exact Finset.mem_image.2 ⟨p, hpC, rfl⟩,
      fun D' hD' hnpD' => ?_⟩
    obtain ⟨D, hD, rfl⟩ := CNF.mem_relabel.1 hD'
    rw [hmap_neg, Clause.lits_relabel, Finset.mem_image] at hnpD'
    obtain ⟨m, hmD, hmeq⟩ := hnpD'
    have hnpD : litNeg p ∈ D.lits := hmap_inj hmeq ▸ hmD
    obtain ⟨l, hlD, hlne, hnlC, hnlne⟩ := hall D hD hnpD
    refine ⟨Prod.map f id l, by rw [Clause.lits_relabel]; exact Finset.mem_image.2 ⟨l, hlD, rfl⟩,
      fun h => hlne (hmap_inj (by rwa [hmap_neg] at h)), ?_,
      fun h => hnlne (hmap_inj (by rwa [hmap_neg] at h))⟩
    rw [hmap_neg, Clause.lits_relabel]
    exact Finset.mem_image.2 ⟨litNeg l, hnlC, rfl⟩

theorem isBlocked_relabel_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (Γ : CNF V) (C : Clause V) :
    IsBlocked (CNF.relabel f hf Γ) (C.relabel f hf) ↔ IsBlocked Γ C := by
  rw [isBlocked_iff, isBlocked_iff]
  constructor
  · rintro ⟨p', hp'⟩
    have hp'C := (isBlockedFor_iff.1 hp').1
    rw [Clause.lits_relabel, Finset.mem_image] at hp'C
    obtain ⟨p, -, rfl⟩ := hp'C
    exact ⟨p, (isBlockedFor_relabel_iff f hf Γ p C).1 hp'⟩
  · rintro ⟨p, hp⟩
    exact ⟨Prod.map f id p, (isBlockedFor_relabel_iff f hf Γ p C).2 hp⟩

theorem exists_clause_relabel_of_vars_subset_image {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) {S : Finset V} {D : Clause W}
    (hD : D.vars ⊆ S.image f) : ∃ C : Clause V, C.vars ⊆ S ∧ C.relabel f hf = D := by
  classical
  let L : LitSet V := (S ×ˢ ({false, true} : Finset Bool)).filter fun l => Prod.map f id l ∈ D.lits
  have hntL : ¬ IsTautological L := by
    rintro ⟨⟨v, b⟩, h1, h2⟩
    have h1' : (f v, b) ∈ D.lits := (Finset.mem_filter.1 h1).2
    have h2' : (f v, !b) ∈ D.lits := (Finset.mem_filter.1 h2).2
    exact D.nontaut ⟨(f v, b), h1', h2'⟩
  refine ⟨⟨L, hntL⟩, fun v hv => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Clause.mem_vars.1 hv
    have hmem := (Finset.mem_filter.1 hb).1
    exact (Finset.mem_product.1 hmem).1
  · ext ⟨w, b⟩
    simp only [Clause.lits_relabel, Finset.mem_image, L, Finset.mem_filter, Finset.mem_product,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨u, b'⟩, ⟨-, huD⟩, hEq⟩
      simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hEq
      exact hEq.1 ▸ hEq.2 ▸ huD
    · intro hwb
      have hwS : w ∈ S.image f := hD (Clause.mem_vars.2 ⟨b, hwb⟩)
      obtain ⟨u, huS, rfl⟩ := Finset.mem_image.1 hwS
      exact ⟨(u, b), ⟨⟨huS, by cases b <;> simp⟩, hwb⟩, rfl⟩

theorem relabel_blockedSetMinus {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (Γ : CNF V) :
    CNF.relabel f hf (blockedSetMinus Γ) = blockedSetMinus (CNF.relabel f hf Γ) := by
  ext D
  rw [CNF.mem_relabel, mem_blockedSetMinus]
  constructor
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨hblk, hvars⟩ := mem_blockedSetMinus.1 hC
    refine ⟨(isBlocked_relabel_iff f hf Γ C).2 hblk, ?_⟩
    rw [Clause.vars_relabel, CNF.vars_relabel]
    exact Finset.image_subset_image hvars
  · rintro ⟨hblkD, hvarsD⟩
    rw [CNF.vars_relabel] at hvarsD
    obtain ⟨C, hvarsC, rfl⟩ := exists_clause_relabel_of_vars_subset_image f hf hvarsD
    exact ⟨C, mem_blockedSetMinus.2 ⟨(isBlocked_relabel_iff f hf Γ C).1 hblkD, hvarsC⟩, rfl⟩

theorem resDerivNoWeak_pullback {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) {Γ : CNF V} {Θ : CNF W} {N : ℕ}
    (h : ResDerivNoWeak (CNF.relabel f hf Γ) Θ N) :
    ∃ Δ : CNF V, ResDerivNoWeak Γ Δ N ∧ Θ = CNF.relabel f hf Δ := by
  induction h with
  | refl => exact ⟨Γ, .refl, rfl⟩
  | @step Θ n C _ hstep ih =>
    obtain ⟨Δ, hΔ, rfl⟩ := ih
    obtain ⟨D', hD', E', hE', w, hres⟩ := resStepNoWeak_iff.1 hstep
    obtain ⟨D, hD, rfl⟩ := CNF.mem_relabel.1 hD'
    obtain ⟨E, hE, rfl⟩ := CNF.mem_relabel.1 hE'
    obtain ⟨hpD', hnpE', hClits⟩ := isResolvent_iff.1 hres
    rw [Clause.lits_relabel, Finset.mem_image] at hpD' hnpE'
    obtain ⟨⟨u, b1⟩, huD, hEq1⟩ := hpD'
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hEq1
    obtain ⟨rfl, rfl⟩ : f u = w ∧ b1 = true := hEq1
    obtain ⟨⟨u', b2⟩, hu'E, hEq2⟩ := hnpE'
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hEq2
    have hu'eq : u' = u := hf hEq2.1
    subst u'; have hb2 : b2 = false := hEq2.2; subst b2
    let L : LitSet V := D.lits.erase (u, true) ∪ E.lits.erase (u, false)
    have hImgL : L.image (Prod.map f id) = C.lits := by
      ext ⟨w', b'⟩
      rw [hClits, Finset.mem_image, Finset.mem_union, Finset.mem_erase, Finset.mem_erase,
        Clause.lits_relabel, Clause.lits_relabel, Finset.mem_image, Finset.mem_image]
      simp only [L, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro ⟨⟨x, bx⟩, ⟨h1, hx⟩ | ⟨h1, hx⟩, hEq⟩
        · simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hEq
          obtain ⟨rfl, rfl⟩ := hEq
          exact Or.inl ⟨fun h => h1 (Prod.ext (hf (Prod.mk.inj h).1) (Prod.mk.inj h).2),
            ⟨(x, bx), hx, rfl⟩⟩
        · simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hEq
          obtain ⟨rfl, rfl⟩ := hEq
          exact Or.inr ⟨fun h => h1 (Prod.ext (hf (Prod.mk.inj h).1) (Prod.mk.inj h).2),
            ⟨(x, bx), hx, rfl⟩⟩
      · rintro (⟨hne, ⟨x, bx⟩, hx, hEq⟩ | ⟨hne, ⟨x, bx⟩, hx, hEq⟩)
        · simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hEq
          obtain ⟨rfl, rfl⟩ := hEq
          exact ⟨(x, bx), Or.inl ⟨fun h => hne (by cases h; rfl), hx⟩, rfl⟩
        · simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hEq
          obtain ⟨rfl, rfl⟩ := hEq
          exact ⟨(x, bx), Or.inr ⟨fun h => hne (by cases h; rfl), hx⟩, rfl⟩
    have hntL : ¬ IsTautological L := by
      rintro ⟨⟨x, bx⟩, h1, h2⟩
      have h1' : (f x, bx) ∈ C.lits := hImgL ▸ Finset.mem_image.2 ⟨(x, bx), h1, rfl⟩
      have h2' : (f x, !bx) ∈ C.lits := hImgL ▸ Finset.mem_image.2 ⟨(x, !bx), h2, rfl⟩
      exact C.nontaut ⟨(f x, bx), h1', h2'⟩
    let C' : Clause V := ⟨L, hntL⟩
    have hC'rel : C'.relabel f hf = C := Clause.ext (by simpa [Clause.lits_relabel] using hImgL)
    have hstep' : ResStepNoWeak Δ C' :=
      resStepNoWeak_iff.2 ⟨D, hD, E, hE, u, isResolvent_iff.2 ⟨huD, hu'E, rfl⟩⟩
    exact ⟨insert C' Δ, hΔ.step hstep', by rw [CNF.relabel_insert, hC'rel]⟩

/-! ### Grid-Indexed `PHPGrid n` and Onto-Functional Characterization of `B⁻(PHPGrid n)` -/

/-- Literal grid `((i, k), true)` over `Fin (n + 1) × Fin n`. -/
def phpGridLit (n : ℕ) (i : Fin (n + 1)) (k : Fin n) : Literal (Fin (n + 1) × Fin n) :=
  ((i, k), true)

theorem validLitGrid_phpGridLit (n : ℕ) : ValidLitGrid (phpGridLit n) :=
  validLitGrid_iff.2 fun _ _ h => h

/-- Grid-indexed `PHP_n` over `Fin (n + 1) × Fin n`. -/
def PHPGrid (n : ℕ) : CNF (Fin (n + 1) × Fin n) :=
  phpOfLits (phpGridLit n) (validLitGrid_phpGridLit n)

/-- Injection sending grid coordinates `(i, k)` to `phpVar n i k : ℕ`. -/
def phpMap (n : ℕ) (p : Fin (n + 1) × Fin n) : ℕ :=
  phpVar n p.1 p.2

theorem phpMap_injective (n : ℕ) : Function.Injective (phpMap n) :=
  phpVar_injective n

theorem relabel_PHPGrid (n : ℕ) :
    CNF.relabel (phpMap n) (phpMap_injective n) (PHPGrid n) = PHP n := by
  ext C
  rw [CNF.mem_relabel, mem_PHP]
  constructor
  · rintro ⟨D, hD, rfl⟩
    rcases mem_phpOfLits.1 hD with ⟨i, rfl⟩ | ⟨i, j, k, hij, rfl⟩
    · refine Or.inl ⟨i, Clause.ext ?_⟩
      ext l
      simp only [Clause.lits_relabel, lits_pigeonClauseOfLits, phpGridLit, lits_phpPigeonClause,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨((i, k), true), ⟨k, rfl⟩, rfl⟩
    · refine Or.inr ⟨i, j, k, hij, Clause.ext ?_⟩
      ext l
      simp only [Clause.lits_relabel, lits_holeClauseOfLits, phpGridLit, lits_phpHoleClause,
        litNeg_mk, Bool.not_true, Finset.image_insert, Finset.image_singleton]
      rfl
  · rintro (⟨i, rfl⟩ | ⟨i, j, k, hij, rfl⟩)
    · refine ⟨pigeonClauseOfLits (phpGridLit n) (validLitGrid_phpGridLit n) i,
        pigeonClauseOfLits_mem_phpOfLits _ _ i, Clause.ext ?_⟩
      ext l
      simp only [Clause.lits_relabel, lits_pigeonClauseOfLits, phpGridLit, lits_phpPigeonClause,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
      · rintro ⟨k, rfl⟩; exact ⟨((i, k), true), ⟨k, rfl⟩, rfl⟩
    · refine ⟨holeClauseOfLits (phpGridLit n) (validLitGrid_phpGridLit n) i j k hij,
        holeClauseOfLits_mem_phpOfLits _ _ i j k hij, Clause.ext ?_⟩
      ext l
      simp only [Clause.lits_relabel, lits_holeClauseOfLits, phpGridLit, lits_phpHoleClause,
        litNeg_mk, Bool.not_true, Finset.image_insert, Finset.image_singleton]
      rfl

/-- A clause over `Fin (n + 1) × Fin n` is an onto-functional PHP clause on `(P, H)` if it is
subsumed by a pigeon clause, hole clause, functional clause, or onto-hole clause on `(P, H)`. -/
def IsOntoFPHPClause {n : ℕ} (P : Finset (Fin (n + 1))) (H : Finset (Fin n))
    (C : Clause (Fin (n + 1) × Fin n)) : Prop :=
  (∃ i ∈ P, ∀ j ∈ H, ((i, j), true) ∈ C.lits) ∨
  (∃ i₁ ∈ P, ∃ i₂ ∈ P, ∃ j ∈ H, i₁ ≠ i₂ ∧
    ((i₁, j), false) ∈ C.lits ∧ ((i₂, j), false) ∈ C.lits) ∨
  (∃ i ∈ P, ∃ j₁ ∈ H, ∃ j₂ ∈ H, j₁ ≠ j₂ ∧
    ((i, j₁), false) ∈ C.lits ∧ ((i, j₂), false) ∈ C.lits) ∨
  (∃ j ∈ H, ∀ i ∈ P, ((i, j), true) ∈ C.lits)

theorem not_isOntoFPHPClause_empty {n : ℕ} {P : Finset (Fin (n + 1))} {H : Finset (Fin n)}
    (hP : P.Nonempty) (hH : H.Nonempty) : ¬ IsOntoFPHPClause P H Clause.empty := by
  rintro (⟨i, _, hi⟩ | ⟨_, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, h1, _⟩ | ⟨j, _, hj⟩)
  · obtain ⟨j, hj⟩ := hH; have := hi j hj; simp at this
  · simp at h1
  · simp at h1
  · obtain ⟨i, hi⟩ := hP; have := hj i hi; simp at this

/-- By Lemma 35, every clause in `PHPGrid n ∪ B⁻(PHPGrid n)` is an onto-functional PHP clause on
`(univ, univ)`. -/
theorem isOntoFPHPClause_of_mem_PHPGrid_union_blocked {n : ℕ}
    {C : Clause (Fin (n + 1) × Fin n)} (hC : C ∈ PHPGrid n ∪ blockedSetMinus (PHPGrid n)) :
    IsOntoFPHPClause Finset.univ Finset.univ C := by
  rcases Finset.mem_union.1 hC with hPHP | hBlk
  · rcases mem_phpOfLits.1 hPHP with ⟨i, rfl⟩ | ⟨i, j, k, hij, rfl⟩
    · refine Or.inl ⟨i, Finset.mem_univ i, fun k _ => ?_⟩
      simp [phpGridLit]
    · refine Or.inr (Or.inl ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, k, Finset.mem_univ k,
        hij, by simp [phpGridLit], by simp [phpGridLit]⟩)
  · obtain ⟨p, hpf⟩ := isBlocked_iff.1 (mem_blockedSetMinus.1 hBlk).1
    obtain ⟨hpC, hall⟩ := isBlockedFor_cross_iff.1 hpf
    obtain ⟨⟨i, k⟩, b⟩ := p
    cases b
    · -- `((i, k), false) ∈ C`: resolve against pigeon clause `P_i` to get `((i, k'), false) ∈ C`
      have hPi := pigeonClauseOfLits_mem_phpOfLits (phpGridLit n) (validLitGrid_phpGridLit n) i
      obtain ⟨l, hlP, hlne, hnlC, -⟩ := hall _ hPi (by simp [phpGridLit])
      simp only [lits_pigeonClauseOfLits, phpGridLit, Finset.mem_image, Finset.mem_univ,
        true_and] at hlP
      obtain ⟨k', rfl⟩ := hlP
      have hne : k ≠ k' := fun h => hlne (by simp [h])
      exact Or.inr (Or.inr (Or.inl ⟨i, Finset.mem_univ i, k, Finset.mem_univ k,
        k', Finset.mem_univ k', hne, hpC, hnlC⟩))
    · -- `((i, k), true) ∈ C`: resolve against every hole clause `H_{i, j, k}` to get onto-hole `k`
      refine Or.inr (Or.inr (Or.inr ⟨k, Finset.mem_univ k, fun j _ => ?_⟩))
      rcases eq_or_ne i j with rfl | hij
      · exact hpC
      · have hH := holeClauseOfLits_mem_phpOfLits (phpGridLit n) (validLitGrid_phpGridLit n)
          i j k hij
        obtain ⟨l, hlH, hlne, hnlC, -⟩ := hall _ hH (by simp [phpGridLit])
        simp only [lits_holeClauseOfLits, phpGridLit, litNeg_mk, Bool.not_true,
          Finset.mem_insert, Finset.mem_singleton] at hlH
        rcases hlH with rfl | rfl
        · exact absurd rfl hlne
        · simpa [litNeg_mk] using hnlC

/-! ### Matching Restrictions and Onto-Functional Derivations -/

/-- Partial assignment matching pigeon `i` to hole `j`: `(i, j) ↦ true`, all other entries in row
`i` or column `j` map to `false`. -/
def phpMatchPair {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    PartialAssign (Fin (n + 1) × Fin n) :=
  fun v =>
    if v.1 = i ∧ v.2 = j then some true
    else if v.1 = i ∨ v.2 = j then some false
    else none

@[simp] theorem phpMatchPair_self {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    phpMatchPair i j (i, j) = some true := by
  simp [phpMatchPair]

theorem phpMatchPair_eq_none {n : ℕ} {i : Fin (n + 1)} {j : Fin n} {v : Fin (n + 1) × Fin n} :
    phpMatchPair i j v = none ↔ v.1 ≠ i ∧ v.2 ≠ j := by
  simp only [phpMatchPair]
  split_ifs with h1 h2
  · simp [h1.1]
  · simp only [false_iff, not_and_or, not_ne_iff]; exact h2
  · push Not at h2; simp [h2]

theorem IsOntoFPHPClause.restrict_matchPair {n : ℕ} {P : Finset (Fin (n + 1))} {H : Finset (Fin n)}
    {i₀ : Fin (n + 1)} {j₀ : Fin n} (hi₀ : i₀ ∈ P) (hj₀ : j₀ ∈ H)
    {C : Clause (Fin (n + 1) × Fin n)} (hC : IsOntoFPHPClause P H C)
    (hnsat : ¬ (phpMatchPair i₀ j₀).SatisfiesClause C) :
    IsOntoFPHPClause (P.erase i₀) (H.erase j₀) (C.restrict (phpMatchPair i₀ j₀)) := by
  rcases hC with ⟨i, hiP, hi⟩ | ⟨i₁, hi1, i₂, hi2, j, hj, hne, h1, h2⟩ |
    ⟨i, hi, j₁, hj1, j₂, hj2, hne, h1, h2⟩ | ⟨j, hjH, hj⟩
  · have hii₀ : i ≠ i₀ := by
      rintro rfl
      exact hnsat (PartialAssign.satisfiesClause_iff.2
        ⟨((i, j₀), true), hi j₀ hj₀, PartialAssign.satisfiesLit_iff.2 (phpMatchPair_self i j₀)⟩)
    refine Or.inl ⟨i, Finset.mem_erase.2 ⟨hii₀, hiP⟩, fun j hj => ?_⟩
    obtain ⟨hjj₀, hjH⟩ := Finset.mem_erase.1 hj
    refine Clause.mem_restrict.2 ⟨hi j hjH, ?_⟩
    rw [PartialAssign.falsifiesLit_iff, phpMatchPair_eq_none.2 ⟨hii₀, hjj₀⟩]
    simp
  · have hjj₀ : j ≠ j₀ := by
      rintro rfl
      by_cases h : i₁ = i₀
      · subst h
        exact hnsat (PartialAssign.satisfiesClause_iff.2 ⟨((i₂, j), false), h2,
          PartialAssign.satisfiesLit_iff.2 (by simp [phpMatchPair, hne.symm])⟩)
      · exact hnsat (PartialAssign.satisfiesClause_iff.2 ⟨((i₁, j), false), h1,
          PartialAssign.satisfiesLit_iff.2 (by simp [phpMatchPair, h])⟩)
    have hi1ne : i₁ ≠ i₀ := by
      rintro rfl
      exact hnsat (PartialAssign.satisfiesClause_iff.2 ⟨((i₁, j), false), h1,
        PartialAssign.satisfiesLit_iff.2 (by simp [phpMatchPair, hjj₀])⟩)
    have hi2ne : i₂ ≠ i₀ := by
      rintro rfl
      exact hnsat (PartialAssign.satisfiesClause_iff.2 ⟨((i₂, j), false), h2,
        PartialAssign.satisfiesLit_iff.2 (by simp [phpMatchPair, hjj₀])⟩)
    refine Or.inr (Or.inl ⟨i₁, Finset.mem_erase.2 ⟨hi1ne, hi1⟩,
      i₂, Finset.mem_erase.2 ⟨hi2ne, hi2⟩, j, Finset.mem_erase.2 ⟨hjj₀, hj⟩, hne, ?_, ?_⟩)
    · refine Clause.mem_restrict.2 ⟨h1, ?_⟩
      rw [PartialAssign.falsifiesLit_iff, phpMatchPair_eq_none.2 ⟨hi1ne, hjj₀⟩]; simp
    · refine Clause.mem_restrict.2 ⟨h2, ?_⟩
      rw [PartialAssign.falsifiesLit_iff, phpMatchPair_eq_none.2 ⟨hi2ne, hjj₀⟩]; simp
  · have hii₀ : i ≠ i₀ := by
      rintro rfl
      by_cases h : j₁ = j₀
      · subst h
        exact hnsat (PartialAssign.satisfiesClause_iff.2 ⟨((i, j₂), false), h2,
          PartialAssign.satisfiesLit_iff.2 (by simp [phpMatchPair, hne.symm])⟩)
      · exact hnsat (PartialAssign.satisfiesClause_iff.2 ⟨((i, j₁), false), h1,
          PartialAssign.satisfiesLit_iff.2 (by simp [phpMatchPair, h])⟩)
    have hj1ne : j₁ ≠ j₀ := by
      rintro rfl
      exact hnsat (PartialAssign.satisfiesClause_iff.2 ⟨((i, j₁), false), h1,
        PartialAssign.satisfiesLit_iff.2 (by simp [phpMatchPair, hii₀])⟩)
    have hj2ne : j₂ ≠ j₀ := by
      rintro rfl
      exact hnsat (PartialAssign.satisfiesClause_iff.2 ⟨((i, j₂), false), h2,
        PartialAssign.satisfiesLit_iff.2 (by simp [phpMatchPair, hii₀])⟩)
    refine Or.inr (Or.inr (Or.inl ⟨i, Finset.mem_erase.2 ⟨hii₀, hi⟩,
      j₁, Finset.mem_erase.2 ⟨hj1ne, hj1⟩, j₂, Finset.mem_erase.2 ⟨hj2ne, hj2⟩, hne, ?_, ?_⟩))
    · refine Clause.mem_restrict.2 ⟨h1, ?_⟩
      rw [PartialAssign.falsifiesLit_iff, phpMatchPair_eq_none.2 ⟨hii₀, hj1ne⟩]; simp
    · refine Clause.mem_restrict.2 ⟨h2, ?_⟩
      rw [PartialAssign.falsifiesLit_iff, phpMatchPair_eq_none.2 ⟨hii₀, hj2ne⟩]; simp
  · have hjj₀ : j ≠ j₀ := by
      rintro rfl
      exact hnsat (PartialAssign.satisfiesClause_iff.2
        ⟨((i₀, j), true), hj i₀ hi₀, PartialAssign.satisfiesLit_iff.2 (phpMatchPair_self i₀ j)⟩)
    refine Or.inr (Or.inr (Or.inr ⟨j, Finset.mem_erase.2 ⟨hjj₀, hjH⟩, fun i hi => ?_⟩))
    obtain ⟨hii₀, hiP⟩ := Finset.mem_erase.1 hi
    refine Clause.mem_restrict.2 ⟨hj i hiP, ?_⟩
    rw [PartialAssign.falsifiesLit_iff, phpMatchPair_eq_none.2 ⟨hii₀, hjj₀⟩]
    simp

/-- Membership in either the onto-functional PHP axiom set on `(P, H)` or the derived list `ls`. -/
def InOntoFPHPOrList {n : ℕ} (P : Finset (Fin (n + 1))) (H : Finset (Fin n))
    (ls : List (Clause (Fin (n + 1) × Fin n))) (C : Clause (Fin (n + 1) × Fin n)) : Prop :=
  IsOntoFPHPClause P H C ∨ C ∈ ls

/-- One derivation step (resolution or weakening) from onto-functional PHP axioms and `ls`. -/
def OntoFPHPStep {n : ℕ} (P : Finset (Fin (n + 1))) (H : Finset (Fin n))
    (ls : List (Clause (Fin (n + 1) × Fin n))) (C : Clause (Fin (n + 1) × Fin n)) : Prop :=
  (∃ D E v, InOntoFPHPOrList P H ls D ∧ InOntoFPHPOrList P H ls E ∧ IsResolvent C D E v) ∨
  (∃ D, InOntoFPHPOrList P H ls D ∧ D.lits ⊆ C.lits)

/-- List of derived clauses (in reverse chronological order) from onto-functional PHP axioms on
`(P, H)`. -/
inductive OntoFPHPDeriv {n : ℕ} (P : Finset (Fin (n + 1))) (H : Finset (Fin n)) :
    List (Clause (Fin (n + 1) × Fin n)) → Prop
  | nil : OntoFPHPDeriv P H []
  | step {ls : List (Clause (Fin (n + 1) × Fin n))} {C : Clause (Fin (n + 1) × Fin n)}
      (h : OntoFPHPDeriv P H ls) (hstep : OntoFPHPStep P H ls C) :
      OntoFPHPDeriv P H (C :: ls)

theorem ontoFPHPDeriv_of_resDerivNoWeak {n : ℕ} {Θ : CNF (Fin (n + 1) × Fin n)} {N : ℕ}
    (h : ResDerivNoWeak (PHPGrid n ∪ blockedSetMinus (PHPGrid n)) Θ N) :
    ∃ ls : List (Clause (Fin (n + 1) × Fin n)),
      OntoFPHPDeriv Finset.univ Finset.univ ls ∧
      ls.length ≤ N ∧
      ∀ C ∈ Θ, InOntoFPHPOrList Finset.univ Finset.univ ls C := by
  induction h with
  | refl =>
    exact ⟨[], .nil, by simp, fun C hC => Or.inl (isOntoFPHPClause_of_mem_PHPGrid_union_blocked hC)⟩
  | @step Δ k C _ hstep ih =>
    obtain ⟨ls, hls, hlen, hmem⟩ := ih
    obtain ⟨D, hD, E, hE, v, hres⟩ := resStepNoWeak_iff.1 hstep
    refine ⟨C :: ls, hls.step (Or.inl ⟨D, E, v, hmem D hD, hmem E hE, hres⟩), by simp; omega, ?_⟩
    intro C' hC'
    rcases Finset.mem_insert.1 hC' with rfl | hC'Δ
    · exact Or.inr List.mem_cons_self
    · rcases hmem C' hC'Δ with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem C h2)

theorem OntoFPHPDeriv.restrict_matchPair {n : ℕ} {P : Finset (Fin (n + 1))} {H : Finset (Fin n)}
    {i₀ : Fin (n + 1)} {j₀ : Fin n} (hi₀ : i₀ ∈ P) (hj₀ : j₀ ∈ H)
    {ls : List (Clause (Fin (n + 1) × Fin n))} (h : OntoFPHPDeriv P H ls) :
    let α := phpMatchPair i₀ j₀
    OntoFPHPDeriv (P.erase i₀) (H.erase j₀)
      (by
        classical
        exact (ls.filter fun C => !decide (α.SatisfiesClause C)).map (Clause.restrict α)) := by
  classical
  set α := phpMatchPair i₀ j₀
  have hIn : ∀ {ms : List (Clause (Fin (n + 1) × Fin n))} {D : Clause (Fin (n + 1) × Fin n)},
      InOntoFPHPOrList P H ms D → ¬ α.SatisfiesClause D →
      InOntoFPHPOrList (P.erase i₀) (H.erase j₀)
        ((ms.filter fun C => !decide (α.SatisfiesClause C)).map (Clause.restrict α))
        (D.restrict α) := by
    intro ms D hD hnsat
    rcases hD with hBase | hMem
    · exact Or.inl (hBase.restrict_matchPair hi₀ hj₀ hnsat)
    · exact Or.inr (List.mem_map.2 ⟨D, List.mem_filter.2 ⟨hMem, by simp [hnsat]⟩, rfl⟩)
  induction h with
  | nil => simpa using OntoFPHPDeriv.nil
  | @step ms C _ hstep ih =>
    by_cases hsatC : α.SatisfiesClause C
    · simpa [hsatC] using ih
    · simp only [List.filter_cons, hsatC, decide_false, Bool.not_false, ↓reduceIte, List.map_cons]
      refine ih.step ?_
      rcases hstep with ⟨D, E, v, hD, hE, hres⟩ | ⟨D, hD, hsub⟩
      · obtain ⟨hpD, hnpE, hClits⟩ := isResolvent_iff.1 hres
        cases hv : α v with
        | none =>
          have hnsatD : ¬ α.SatisfiesClause D := by
            intro hsatD
            obtain ⟨l, hlD, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 hsatD
            by_cases hlv : l = (v, true)
            · rw [hlv] at hsatl; rw [PartialAssign.satisfiesLit_iff, hv] at hsatl; cases hsatl
            · exact hsatC (PartialAssign.satisfiesClause_iff.2
                ⟨l, hClits ▸ Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hlv, hlD⟩), hsatl⟩)
          have hnsatE : ¬ α.SatisfiesClause E := by
            intro hsatE
            obtain ⟨l, hlE, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 hsatE
            by_cases hlv : l = (v, false)
            · rw [hlv] at hsatl; rw [PartialAssign.satisfiesLit_iff, hv] at hsatl; cases hsatl
            · exact hsatC (PartialAssign.satisfiesClause_iff.2
                ⟨l, hClits ▸ Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hlv, hlE⟩), hsatl⟩)
          refine Or.inl ⟨D.restrict α, E.restrict α, v, hIn hD hnsatD, hIn hE hnsatE,
            isResolvent_iff.2 ⟨?_, ?_, ?_⟩⟩
          · exact Clause.mem_restrict.2 ⟨hpD, by rw [PartialAssign.falsifiesLit_iff, hv]; simp⟩
          · exact Clause.mem_restrict.2 ⟨hnpE, by rw [PartialAssign.falsifiesLit_iff, hv]; simp⟩
          · ext l
            simp only [Clause.mem_restrict, hClits, Finset.mem_union, Finset.mem_erase]
            tauto
        | some b =>
          cases b
          · -- `α v = some false`: `(v, true)` is falsified, so `D|α ⊆ C|α`
            have hnsatD : ¬ α.SatisfiesClause D := by
              intro hsatD
              obtain ⟨l, hlD, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 hsatD
              by_cases hlv : l = (v, true)
              · rw [hlv, PartialAssign.satisfiesLit_iff, hv] at hsatl; cases hsatl
              · exact hsatC (PartialAssign.satisfiesClause_iff.2
                  ⟨l, hClits ▸ Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hlv, hlD⟩), hsatl⟩)
            refine Or.inr ⟨D.restrict α, hIn hD hnsatD, fun l hl => ?_⟩
            obtain ⟨hlD, hnf⟩ := Clause.mem_restrict.1 hl
            have hne : l ≠ (v, true) := by
              rintro rfl; exact hnf (by rw [PartialAssign.falsifiesLit_iff, hv]; rfl)
            exact Clause.mem_restrict.2
              ⟨hClits ▸ Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, hlD⟩), hnf⟩
          · -- `α v = some true`: `(v, false)` is falsified, so `E|α ⊆ C|α`
            have hnsatE : ¬ α.SatisfiesClause E := by
              intro hsatE
              obtain ⟨l, hlE, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 hsatE
              by_cases hlv : l = (v, false)
              · rw [hlv, PartialAssign.satisfiesLit_iff, hv] at hsatl; cases hsatl
              · exact hsatC (PartialAssign.satisfiesClause_iff.2
                  ⟨l, hClits ▸ Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hlv, hlE⟩), hsatl⟩)
            refine Or.inr ⟨E.restrict α, hIn hE hnsatE, fun l hl => ?_⟩
            obtain ⟨hlE, hnf⟩ := Clause.mem_restrict.1 hl
            have hne : l ≠ (v, false) := by
              rintro rfl; exact hnf (by rw [PartialAssign.falsifiesLit_iff, hv]; rfl)
            exact Clause.mem_restrict.2
              ⟨hClits ▸ Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne, hlE⟩), hnf⟩
      · have hnsatD : ¬ α.SatisfiesClause D := fun hsatD => by
          obtain ⟨l, hlD, hsatl⟩ := PartialAssign.satisfiesClause_iff.1 hsatD
          exact hsatC (PartialAssign.satisfiesClause_iff.2 ⟨l, hsub hlD, hsatl⟩)
        refine Or.inr ⟨D.restrict α, hIn hD hnsatD, fun l hl => ?_⟩
        obtain ⟨hlD, hnf⟩ := Clause.mem_restrict.1 hl
        exact Clause.mem_restrict.2 ⟨hsub hlD, hnf⟩

/-! ### Critical Assignments and Monotone Width Bound (Beame–Pitassi) -/

/-- A critical assignment `g : Fin n → Fin (n + 1)` maps `H` injectively into `P`. -/
def PHPCrit {n : ℕ} (P : Finset (Fin (n + 1))) (H : Finset (Fin n))
    (g : Fin n → Fin (n + 1)) : Prop :=
  (∀ j ∈ H, g j ∈ P) ∧ Set.InjOn g H

/-- Total truth assignment induced by `g` on holes `H`: `(i, j) ↦ true` iff `j ∈ H ∧ g j = i`. -/
def phpCritAssign {n : ℕ} (H : Finset (Fin n)) (g : Fin n → Fin (n + 1))
    (v : Fin (n + 1) × Fin n) : Bool :=
  decide (v.2 ∈ H ∧ g v.2 = v.1)

/-- Pairs `(i, j) ∈ P ×ˢ H` whose matching assignment satisfies `C`. -/
noncomputable def phpSatPairs {n : ℕ} (P : Finset (Fin (n + 1))) (H : Finset (Fin n))
    (C : Clause (Fin (n + 1) × Fin n)) : Finset (Fin (n + 1) × Fin n) := by
  classical exact (P ×ˢ H).filter fun p => (phpMatchPair p.1 p.2).SatisfiesClause C

theorem mem_phpSatPairs {n : ℕ} {P : Finset (Fin (n + 1))} {H : Finset (Fin n)}
    {C : Clause (Fin (n + 1) × Fin n)} {p : Fin (n + 1) × Fin n} :
    p ∈ phpSatPairs P H C ↔ p ∈ P ×ˢ H ∧ (phpMatchPair p.1 p.2).SatisfiesClause C := by
  classical simp [phpSatPairs]

theorem phpSatPairs_subset {n : ℕ} {P' P : Finset (Fin (n + 1))} {H' H : Finset (Fin n)}
    {C' C : Clause (Fin (n + 1) × Fin n)} (hP : P' ⊆ P) (hH : H' ⊆ H) (hC : C'.lits ⊆ C.lits) :
    phpSatPairs P' H' C' ⊆ phpSatPairs P H C := by
  intro p hp
  obtain ⟨hpPH, hsatC'⟩ := mem_phpSatPairs.1 hp
  obtain ⟨l, hl, hsat⟩ := PartialAssign.satisfiesClause_iff.1 hsatC'
  exact mem_phpSatPairs.2 ⟨Finset.product_subset_product hP hH hpPH,
    PartialAssign.satisfiesClause_iff.2 ⟨l, hC hl, hsat⟩⟩

/-- Pigeons `i ∈ P` left unmatched by some critical assignment falsifying `C`. -/
noncomputable def phpFalsifiedPigeons {n : ℕ} (P : Finset (Fin (n + 1))) (H : Finset (Fin n))
    (C : Clause (Fin (n + 1) × Fin n)) : Finset (Fin (n + 1)) := by
  classical
  exact P.filter fun i => ∃ g, PHPCrit P H g ∧ i ∉ H.image g ∧
    ¬ TotalSatisfiesClause (phpCritAssign H g) C

theorem mem_phpFalsifiedPigeons {n : ℕ} {P : Finset (Fin (n + 1))} {H : Finset (Fin n)}
    {C : Clause (Fin (n + 1) × Fin n)} {i : Fin (n + 1)} :
    i ∈ phpFalsifiedPigeons P H C ↔
      i ∈ P ∧ ∃ g, PHPCrit P H g ∧ i ∉ H.image g ∧
        ¬ TotalSatisfiesClause (phpCritAssign H g) C := by
  classical simp [phpFalsifiedPigeons]

theorem phpFalsifiedPigeons_subset {n : ℕ} (P : Finset (Fin (n + 1))) (H : Finset (Fin n))
    (C : Clause (Fin (n + 1) × Fin n)) : phpFalsifiedPigeons P H C ⊆ P :=
  fun _ hi => (mem_phpFalsifiedPigeons.1 hi).1

private theorem eq_of_not_mem_image_of_phpCrit {n : ℕ} {P : Finset (Fin (n + 1))}
    {H : Finset (Fin n)} {g : Fin n → Fin (n + 1)} (hP : P.card = H.card + 1)
    (hg : PHPCrit P H g) {i₁ i₂ : Fin (n + 1)} (hi1 : i₁ ∈ P) (hi2 : i₂ ∈ P)
    (h1 : i₁ ∉ H.image g) (h2 : i₂ ∉ H.image g) : i₁ = i₂ := by
  by_contra hne
  have hsub : H.image g ⊆ P := Finset.image_subset_iff.2 hg.1
  have hcard : (H.image g).card = H.card := Finset.card_image_of_injOn hg.2
  have hpair : ({i₁, i₂} : Finset (Fin (n + 1))) ⊆ P \ H.image g :=
    Finset.insert_subset_iff.2
      ⟨Finset.mem_sdiff.2 ⟨hi1, h1⟩, Finset.singleton_subset_iff.2 (Finset.mem_sdiff.2 ⟨hi2, h2⟩)⟩
  have hle := (Finset.card_le_card hpair).trans_eq (Finset.card_sdiff_of_subset hsub)
  rw [Finset.card_pair hne, hcard, hP] at hle
  omega

private theorem exists_phpCrit_not_mem_image {n : ℕ} {P : Finset (Fin (n + 1))} {H : Finset (Fin n)}
    (hP : P.card = H.card + 1) {i₀ : Fin (n + 1)} (hi₀ : i₀ ∈ P) :
    ∃ g, PHPCrit P H g ∧ i₀ ∉ H.image g := by
  have hcard : Fintype.card H = Fintype.card (P.erase i₀) := by
    rw [Fintype.card_coe, Fintype.card_coe, Finset.card_erase_of_mem hi₀, hP]; omega
  let e : H ≃ P.erase i₀ := Fintype.equivOfCardEq hcard
  let g : Fin n → Fin (n + 1) := fun j => if hj : j ∈ H then (e ⟨j, hj⟩).1 else i₀
  refine ⟨g, ⟨fun j hj => ?_, fun j₁ hj₁ j₂ hj₂ heq => ?_⟩, ?_⟩
  · simp only [g, dite_eq_left hj]
    exact Finset.erase_subset i₀ P (e ⟨j, hj⟩).2
  · rw [Finset.mem_coe] at hj₁ hj₂
    simp only [g, dite_eq_left hj₁, dite_eq_left hj₂] at heq
    simpa using e.injective (Subtype.ext heq)
  · intro h
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.1 h
    simp only [g, dite_eq_left hj] at heq
    exact (Finset.mem_erase.1 (e ⟨j, hj⟩).2).1 heq

private theorem phpCrit_update {n : ℕ} {P : Finset (Fin (n + 1))} {H : Finset (Fin n)}
    {g : Fin n → Fin (n + 1)} (hg : PHPCrit P H g) {i₀ : Fin (n + 1)} (hi₀ : i₀ ∈ P)
    (h0 : i₀ ∉ H.image g) {j : Fin n} :
    PHPCrit P H (Function.update g j i₀) := by
  refine ⟨fun y hy => ?_, fun y₁ hy₁ y₂ hy₂ heq => ?_⟩
  · rw [Function.update_apply]; split_ifs
    · exact hi₀
    · exact hg.1 y hy
  · simp only [Function.update_apply] at heq
    split_ifs at heq with h1 h2 h2
    · exact h1.trans h2.symm
    · exact absurd (heq ▸ Finset.mem_image_of_mem g hy₂) h0
    · exact absurd (heq.symm ▸ Finset.mem_image_of_mem g hy₁) h0
    · exact hg.2 hy₁ hy₂ heq

private theorem not_mem_image_update {n : ℕ} {P : Finset (Fin (n + 1))} {H : Finset (Fin n)}
    {g : Fin n → Fin (n + 1)} (hg : PHPCrit P H g) {i₀ : Fin (n + 1)} (h0 : i₀ ∉ H.image g)
    {j : Fin n} (hj : j ∈ H) :
    g j ∉ H.image (Function.update g j i₀) := by
  intro h
  obtain ⟨y, hy, heq⟩ := Finset.mem_image.1 h
  rw [Function.update_apply] at heq
  split_ifs at heq with hyj
  · exact h0 (heq ▸ Finset.mem_image_of_mem g hj)
  · exact hyj (hg.2 hy hj heq)

private theorem phpMatchPair_eq_some_of_critAssign_ne {n : ℕ} {H : Finset (Fin n)}
    {g : Fin n → Fin (n + 1)} {i₀ : Fin (n + 1)} {j : Fin n} (hj : j ∈ H)
    {v : Fin (n + 1) × Fin n}
    (hne : phpCritAssign H g v ≠ phpCritAssign H (Function.update g j i₀) v) :
    phpMatchPair i₀ j v = some (phpCritAssign H (Function.update g j i₀) v) := by
  obtain ⟨x, y⟩ := v
  obtain rfl : y = j := by_contra fun hyj => hne (by simp [phpCritAssign, hyj])
  rcases eq_or_ne x i₀ with rfl | hxi₀
  · simp [phpMatchPair, phpCritAssign, hj]
  · simp [phpMatchPair, phpCritAssign, hj, hxi₀, Ne.symm hxi₀]

private theorem card_phpFalsifiedPigeons_le_one_of_isOntoFPHPClause {n : ℕ}
    {P : Finset (Fin (n + 1))} {H : Finset (Fin n)} (hP : P.card = H.card + 1)
    {C : Clause (Fin (n + 1) × Fin n)} (hC : IsOntoFPHPClause P H C) :
    (phpFalsifiedPigeons P H C).card ≤ 1 := by
  refine Finset.card_le_one.2 fun i₁ hi1 i₂ hi2 => ?_
  obtain ⟨hi1P, g1, hg1, h1, hc1⟩ := mem_phpFalsifiedPigeons.1 hi1
  obtain ⟨hi2P, g2, hg2, h2, hc2⟩ := mem_phpFalsifiedPigeons.1 hi2
  rcases hC with ⟨i₀, hi₀P, hi₀⟩ | ⟨a₁, _, a₂, _, j, hj, hne, hl1, hl2⟩ |
    ⟨a, _, j₁, hj1, j₂, hj2, hne, hl1, hl2⟩ | ⟨j, hjH, hj⟩
  · have hnot1 : i₀ ∉ H.image g1 := by
      rintro hmem
      obtain ⟨j, hjH, hgj⟩ := Finset.mem_image.1 hmem
      exact hc1 (totalSatisfiesClause_iff.2 ⟨((i₀, j), true), hi₀ j hjH,
        by simp [phpCritAssign, hjH, hgj]⟩)
    have hnot2 : i₀ ∉ H.image g2 := by
      rintro hmem
      obtain ⟨j, hjH, hgj⟩ := Finset.mem_image.1 hmem
      exact hc2 (totalSatisfiesClause_iff.2 ⟨((i₀, j), true), hi₀ j hjH,
        by simp [phpCritAssign, hjH, hgj]⟩)
    exact (eq_of_not_mem_image_of_phpCrit hP hg1 hi1P hi₀P h1 hnot1).trans
      (eq_of_not_mem_image_of_phpCrit hP hg2 hi₀P hi2P hnot2 h2)
  · exfalso
    by_cases h : g1 j = a₁
    · have hne2 : g1 j ≠ a₂ := h ▸ hne
      exact hc1 (totalSatisfiesClause_iff.2 ⟨((a₂, j), false), hl2,
        by simp [phpCritAssign, hne2]⟩)
    · exact hc1 (totalSatisfiesClause_iff.2 ⟨((a₁, j), false), hl1,
        by simp [phpCritAssign, h]⟩)
  · exfalso
    by_cases h : g1 j₁ = a
    · have hne2 : g1 j₂ ≠ a := fun h2 => hne (hg1.2 hj1 hj2 (h.trans h2.symm))
      exact hc1 (totalSatisfiesClause_iff.2 ⟨((a, j₂), false), hl2,
        by simp [phpCritAssign, hne2]⟩)
    · exact hc1 (totalSatisfiesClause_iff.2 ⟨((a, j₁), false), hl1,
        by simp [phpCritAssign, h]⟩)
  · exfalso
    exact hc1 (totalSatisfiesClause_iff.2 ⟨((g1 j, j), true), hj (g1 j) (hg1.1 j hjH),
      by simp [phpCritAssign, hjH]⟩)

private theorem card_phpFalsifiedPigeons_resolvent_le {n : ℕ}
    (P : Finset (Fin (n + 1))) (H : Finset (Fin n))
    {C D E : Clause (Fin (n + 1) × Fin n)} {v : Fin (n + 1) × Fin n}
    (hres : IsResolvent C D E v) :
    (phpFalsifiedPigeons P H C).card ≤
      (phpFalsifiedPigeons P H D).card + (phpFalsifiedPigeons P H E).card := by
  classical
  refine (Finset.card_le_card fun i hi => ?_).trans (Finset.card_union_le _ _)
  obtain ⟨hiP, g, hg, h0, hnsatC⟩ := mem_phpFalsifiedPigeons.1 hi
  by_cases hD : TotalSatisfiesClause (phpCritAssign H g) D
  · refine Finset.mem_union_right _ (mem_phpFalsifiedPigeons.2 ⟨hiP, g, hg, h0, fun hE => ?_⟩)
    obtain ⟨_, _, hClits⟩ := isResolvent_iff.1 hres
    obtain ⟨l₁, hl1, hs1⟩ := totalSatisfiesClause_iff.1 hD
    obtain ⟨l₂, hl2, hs2⟩ := totalSatisfiesClause_iff.1 hE
    cases hv : phpCritAssign H g v
    · exact hnsatC (totalSatisfiesClause_iff.2 ⟨l₁, hClits ▸ Finset.mem_union_left _
        (Finset.mem_erase.2 ⟨by rintro rfl; simp [hv] at hs1, hl1⟩), hs1⟩)
    · exact hnsatC (totalSatisfiesClause_iff.2 ⟨l₂, hClits ▸ Finset.mem_union_right _
        (Finset.mem_erase.2 ⟨by rintro rfl; simp [hv] at hs2, hl2⟩), hs2⟩)
  · exact Finset.mem_union_left _ (mem_phpFalsifiedPigeons.2 ⟨hiP, g, hg, h0, hD⟩)

private theorem card_phpFalsifiedPigeons_weak_le {n : ℕ}
    (P : Finset (Fin (n + 1))) (H : Finset (Fin n))
    {C D : Clause (Fin (n + 1) × Fin n)} (hsub : D.lits ⊆ C.lits) :
    (phpFalsifiedPigeons P H C).card ≤ (phpFalsifiedPigeons P H D).card := by
  refine Finset.card_le_card fun i hi => ?_
  obtain ⟨hiP, g, hg, h0, hnsatC⟩ := mem_phpFalsifiedPigeons.1 hi
  refine mem_phpFalsifiedPigeons.2 ⟨hiP, g, hg, h0, fun hD => ?_⟩
  obtain ⟨l, hlD, hsatl⟩ := totalSatisfiesClause_iff.1 hD
  exact hnsatC (totalSatisfiesClause_iff.2 ⟨l, hsub hlD, hsatl⟩)

private theorem phpFalsifiedPigeons_empty {n : ℕ} {P : Finset (Fin (n + 1))} {H : Finset (Fin n)}
    (hP : P.card = H.card + 1) : phpFalsifiedPigeons P H Clause.empty = P := by
  ext i
  rw [mem_phpFalsifiedPigeons]
  refine ⟨fun h => h.1, fun hi => ⟨hi, ?_⟩⟩
  obtain ⟨g, hg, h0⟩ := exists_phpCrit_not_mem_image hP hi
  exact ⟨g, hg, h0, fun hsat => by
    obtain ⟨_, hl, _⟩ := totalSatisfiesClause_iff.1 hsat
    simp at hl⟩

private theorem forall_or_exists_card_phpFalsifiedPigeons {n : ℕ}
    {P : Finset (Fin (n + 1))} {H : Finset (Fin n)}
    (hP : P.card = H.card + 1) (hH : 3 ≤ H.card)
    {ls : List (Clause (Fin (n + 1) × Fin n))} (h : OntoFPHPDeriv P H ls) :
    (∀ C ∈ ls, 3 * (phpFalsifiedPigeons P H C).card < P.card) ∨
      ∃ C ∈ ls, P.card ≤ 3 * (phpFalsifiedPigeons P H C).card ∧
        3 * (phpFalsifiedPigeons P H C).card ≤ 2 * P.card := by
  induction h with
  | nil => exact Or.inl (by simp)
  | @step ms C _ hstep ih =>
    rcases ih with hall | ⟨D, hD, hD1, hD2⟩
    · have hSmall : ∀ X, InOntoFPHPOrList P H ms X →
          3 * (phpFalsifiedPigeons P H X).card < P.card := by
        intro X hX
        rcases hX with hBase | hMem
        · have := card_phpFalsifiedPigeons_le_one_of_isOntoFPHPClause hP hBase
          omega
        · exact hall X hMem
      have hCle : 3 * (phpFalsifiedPigeons P H C).card ≤ 2 * P.card := by
        rcases hstep with ⟨D, E, v, hD, hE, hres⟩ | ⟨D, hD, hsub⟩
        · have h1 := hSmall D hD
          have h2 := hSmall E hE
          have h3 := card_phpFalsifiedPigeons_resolvent_le P H hres
          omega
        · have h1 := hSmall D hD
          have h2 := card_phpFalsifiedPigeons_weak_le P H hsub
          omega
      by_cases h3 : 3 * (phpFalsifiedPigeons P H C).card < P.card
      · exact Or.inl fun X hX => (List.mem_cons.1 hX).elim (fun h => h ▸ h3) (hall X)
      · exact Or.inr ⟨C, List.mem_cons_self, by omega, hCle⟩
    · exact Or.inr ⟨D, List.mem_cons_of_mem C hD, hD1, hD2⟩

private theorem sub_le_card_filter_phpSatPairs {n : ℕ}
    {P : Finset (Fin (n + 1))} {H : Finset (Fin n)} (hP : P.card = H.card + 1)
    {C : Clause (Fin (n + 1) × Fin n)} {i₀ : Fin (n + 1)}
    (hi₀ : i₀ ∈ phpFalsifiedPigeons P H C) :
    P.card - (phpFalsifiedPigeons P H C).card ≤
      ((phpSatPairs P H C).filter fun p => p.1 = i₀).card := by
  set S := phpFalsifiedPigeons P H C
  obtain ⟨hi₀P, g, hg, h0, hnsat0⟩ := mem_phpFalsifiedPigeons.1 hi₀
  have hsub : P \ S ⊆ (H.filter fun j => (i₀, j) ∈ phpSatPairs P H C).image g := by
    intro i₁ hi1
    obtain ⟨hi1P, hi1S⟩ := Finset.mem_sdiff.1 hi1
    have hne : i₁ ≠ i₀ := fun h => hi1S (h ▸ hi₀)
    have hi1Img : i₁ ∈ H.image g := by
      by_contra hnot
      exact hne (eq_of_not_mem_image_of_phpCrit hP hg hi1P hi₀P hnot h0)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi1Img
    refine Finset.mem_image_of_mem g (Finset.mem_filter.2 ⟨hj, ?_⟩)
    have hsat1 : TotalSatisfiesClause (phpCritAssign H (Function.update g j i₀)) C := by
      by_contra hnsat1
      exact hi1S (mem_phpFalsifiedPigeons.2 ⟨hg.1 j hj, Function.update g j i₀,
        phpCrit_update hg hi₀P h0, not_mem_image_update hg h0 hj, hnsat1⟩)
    obtain ⟨l, hlC, hl1⟩ := totalSatisfiesClause_iff.1 hsat1
    have hne' : phpCritAssign H g l.1 ≠ phpCritAssign H (Function.update g j i₀) l.1 := fun h =>
      hnsat0 (totalSatisfiesClause_iff.2 ⟨l, hlC, h.trans hl1⟩)
    refine mem_phpSatPairs.2 ⟨Finset.mem_product.2 ⟨hi₀P, hj⟩,
      PartialAssign.satisfiesClause_iff.2 ⟨l, hlC, PartialAssign.satisfiesLit_iff.2
        ((phpMatchPair_eq_some_of_critAssign_ne hj hne').trans (congrArg some hl1))⟩⟩
  have hSP : S ⊆ P := phpFalsifiedPigeons_subset P H C
  calc P.card - S.card = (P \ S).card := (Finset.card_sdiff_of_subset hSP).symm
    _ ≤ ((H.filter fun j => (i₀, j) ∈ phpSatPairs P H C).image g).card := Finset.card_le_card hsub
    _ ≤ (H.filter fun j => (i₀, j) ∈ phpSatPairs P H C).card := Finset.card_image_le
    _ ≤ ((phpSatPairs P H C).filter fun p => p.1 = i₀).card := by
      refine Finset.card_le_card_of_injOn (fun j => (i₀, j))
        (fun j hj => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj).2, rfl⟩)
        (fun _ _ _ _ heq => (Prod.mk.inj heq).2)

private theorem card_phpFalsifiedPigeons_mul_le_card_phpSatPairs {n : ℕ}
    {P : Finset (Fin (n + 1))} {H : Finset (Fin n)} (hP : P.card = H.card + 1)
    (C : Clause (Fin (n + 1) × Fin n)) :
    (phpFalsifiedPigeons P H C).card * (P.card - (phpFalsifiedPigeons P H C).card) ≤
      (phpSatPairs P H C).card := by
  set S := phpFalsifiedPigeons P H C
  calc S.card * (P.card - S.card) = ∑ _i₀ ∈ S, (P.card - S.card) := by simp
    _ ≤ ∑ i₀ ∈ S, ((phpSatPairs P H C).filter fun p => p.1 = i₀).card :=
      Finset.sum_le_sum fun i₀ hi₀ => sub_le_card_filter_phpSatPairs hP hi₀
    _ = (S.biUnion fun i₀ => (phpSatPairs P H C).filter fun p => p.1 = i₀).card := by
      refine (Finset.card_biUnion fun i₁ _ i₂ _ hne =>
        Finset.disjoint_left.2 fun p hp1 hp2 => ?_).symm
      exact hne ((Finset.mem_filter.1 hp1).2.symm.trans (Finset.mem_filter.1 hp2).2)
    _ ≤ (phpSatPairs P H C).card := Finset.card_le_card fun p hp => by
      obtain ⟨_, -, hp⟩ := Finset.mem_biUnion.1 hp
      exact (Finset.mem_filter.1 hp).1

private theorem exists_le_card_phpSatPairs {n : ℕ}
    {P : Finset (Fin (n + 1))} {H : Finset (Fin n)} (hP : P.card = H.card + 1) (hH : 3 ≤ H.card)
    {ls : List (Clause (Fin (n + 1) × Fin n))} (h : OntoFPHPDeriv P H ls)
    (hempty : Clause.empty ∈ ls) :
    ∃ C ∈ ls, 2 * H.card ^ 2 ≤ 9 * (phpSatPairs P H C).card := by
  rcases forall_or_exists_card_phpFalsifiedPigeons hP hH h with hall | ⟨C, hC, h1, h2⟩
  · have h' := hall Clause.empty hempty
    rw [phpFalsifiedPigeons_empty hP] at h'
    omega
  · refine ⟨C, hC, ?_⟩
    set s := (phpFalsifiedPigeons P H C).card
    have hsP : s ≤ P.card := Finset.card_le_card (phpFalsifiedPigeons_subset P H C)
    set r := P.card - s
    have hsr : s + r = P.card := by omega
    set a := 2 * s - r
    set b := 2 * r - s
    have ha : r + a = 2 * s := by omega
    have hb : s + b = 2 * r := by omega
    have hkey : 2 * H.card ^ 2 ≤ 9 * s * r := by nlinarith
    have hmul := card_phpFalsifiedPigeons_mul_le_card_phpSatPairs hP C
    exact hkey.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 9 hmul)

/-! ### Greedy Matching Restriction and Exponential Lower Bound -/

private theorem sum_countP_mem_eq_sum_card {α β : Type*} [DecidableEq α] (U : Finset α)
    (S : β → Finset α) :
    ∀ F : List β, (∀ c ∈ F, S c ⊆ U) →
      ∑ x ∈ U, F.countP (fun c => decide (x ∈ S c)) = (F.map fun c => (S c).card).sum
  | [], _ => by simp
  | c :: F, hF => by
    simp only [List.countP_cons, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [sum_countP_mem_eq_sum_card U S F fun e he => hF e (List.mem_cons_of_mem _ he), add_comm]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext x
    simp only [decide_eq_true_eq, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hx => hF c List.mem_cons_self hx

private theorem exists_le_countP_mem {α β : Type*} [DecidableEq α] (U : Finset α)
    (S : β → Finset α) (d : ℕ) (F : List β) (hU : U.Nonempty) (hF : ∀ c ∈ F, S c ⊆ U)
    (hwide : ∀ c ∈ F, d ≤ (S c).card) :
    ∃ x ∈ U, d * F.length ≤ F.countP (fun c => decide (x ∈ S c)) * U.card := by
  refine Finset.exists_le_of_sum_le hU ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, sum_countP_mem_eq_sum_card U S F hF]
  have hge : F.length * d ≤ (F.map fun c => (S c).card).sum := by
    induction F with
    | nil => simp
    | cons c rest ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have h1 := hwide c List.mem_cons_self
      have h2 := ih (fun e he => hF e (List.mem_cons_of_mem _ he))
        (fun e he => hwide e (List.mem_cons_of_mem _ he))
      nlinarith
  nlinarith

private theorem exists_restrict_countP_phpSatPairs {n : ℕ}
    {P : Finset (Fin (n + 1))} {H : Finset (Fin n)} {K d : ℕ}
    (hP : P.Nonempty) (hH : H.Nonempty) (hd : 0 < d) (hK : P.card * H.card ≤ K * d)
    {ls : List (Clause (Fin (n + 1) × Fin n))} (h : OntoFPHPDeriv P H ls)
    (hempty : Clause.empty ∈ ls) :
    ∃ i₀ ∈ P, ∃ j₀ ∈ H, ∃ ls',
      OntoFPHPDeriv (P.erase i₀) (H.erase j₀) ls' ∧ Clause.empty ∈ ls' ∧
      K * ls'.countP (fun C => decide (d ≤ (phpSatPairs (P.erase i₀) (H.erase j₀) C).card)) ≤
        (K - 1) * ls.countP (fun C => decide (d ≤ (phpSatPairs P H C).card)) := by
  classical
  let wide (P₁ : Finset (Fin (n + 1))) (H₁ : Finset (Fin n))
      (C : Clause (Fin (n + 1) × Fin n)) : Bool :=
    decide (d ≤ (phpSatPairs P₁ H₁ C).card)
  set F := ls.filter (wide P H)
  have hFlen : F.length = ls.countP (wide P H) := by rw [List.countP_eq_length_filter]
  obtain ⟨⟨i₀, j₀⟩, hpU, hmany⟩ := exists_le_countP_mem (P ×ˢ H) (phpSatPairs P H) d F
    (hP.product hH) (fun C _ p hp => (mem_phpSatPairs.1 hp).1)
    (fun C hC => by simpa [wide] using (List.mem_filter.1 hC).2)
  obtain ⟨hi₀, hj₀⟩ := Finset.mem_product.1 hpU
  rw [Finset.card_product, hFlen] at hmany
  let α := phpMatchPair i₀ j₀
  let ls' := (ls.filter fun C => !decide (α.SatisfiesClause C)).map (Clause.restrict α)
  have hderiv' : OntoFPHPDeriv (P.erase i₀) (H.erase j₀) ls' := h.restrict_matchPair hi₀ hj₀
  have hempty' : Clause.empty ∈ ls' :=
    List.mem_map.2 ⟨Clause.empty, List.mem_filter.2 ⟨hempty, by simp⟩, Clause.restrict_empty α⟩
  refine ⟨i₀, hi₀, j₀, hj₀, ls', hderiv', hempty', ?_⟩
  have hfg : ls'.countP (wide (P.erase i₀) (H.erase j₀)) +
      F.countP (fun C => decide ((i₀, j₀) ∈ phpSatPairs P H C)) ≤ ls.countP (wide P H) := by
    have hstep : ∀ ms : List (Clause (Fin (n + 1) × Fin n)),
        ((ms.filter fun C => !decide (α.SatisfiesClause C)).map (Clause.restrict α)).countP
          (wide (P.erase i₀) (H.erase j₀)) +
        (ms.filter (wide P H)).countP (fun C => decide ((i₀, j₀) ∈ phpSatPairs P H C)) ≤
        ms.countP (wide P H) := by
      intro ms
      induction ms with
      | nil => simp
      | cons C rest ih =>
        simp only [List.filter_cons, List.countP_cons]
        by_cases hsat : α.SatisfiesClause C
        · simp only [hsat, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hmemPair : (i₀, j₀) ∈ phpSatPairs P H C :=
            mem_phpSatPairs.2 ⟨Finset.mem_product.2 ⟨hi₀, hj₀⟩, hsat⟩
          cases hw : wide P H C
          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [↓reduceIte, List.countP_cons, hmemPair, decide_true]; omega
        · simp only [hsat, decide_false, Bool.not_false, ↓reduceIte, List.map_cons,
            List.countP_cons]
          have hnotPair : (i₀, j₀) ∉ phpSatPairs P H C := fun hm =>
            hsat (mem_phpSatPairs.1 hm).2
          have hmono : wide (P.erase i₀) (H.erase j₀) (C.restrict α) = true →
              wide P H C = true := by
            intro h1
            simp only [wide, decide_eq_true_eq] at h1 ⊢
            exact h1.trans (Finset.card_le_card (phpSatPairs_subset (Finset.erase_subset _ _)
              (Finset.erase_subset _ _) (fun _ hl => (Clause.mem_restrict.1 hl).1)))
          cases hw : wide P H C
          · have hw' : wide (P.erase i₀) (H.erase j₀) (C.restrict α) = false := by
              cases h1 : wide (P.erase i₀) (H.erase j₀) (C.restrict α)
              · rfl
              · have := hmono h1; rw [hw] at this; cases this
            simp only [hw', Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [↓reduceIte, List.countP_cons, hnotPair, decide_false, Bool.false_eq_true]
            split_ifs <;> omega
    exact hstep ls
  set f := ls.countP (wide P H)
  set f' := ls'.countP (wide (P.erase i₀) (H.erase j₀))
  set g := F.countP (fun C => decide ((i₀, j₀) ∈ phpSatPairs P H C))
  have hdg : d * f ≤ d * (K * g) := by
    calc d * f ≤ g * (K * d) := hmany.trans (Nat.mul_le_mul_left g hK)
      _ = d * (K * g) := by ring
  have hfg' : f ≤ K * g := Nat.le_of_mul_le_mul_left hdg hd
  have hK1 : 1 ≤ K := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_mul] at hK
    have := Nat.mul_pos (Finset.card_pos.2 hP) (Finset.card_pos.2 hH)
    omega
  set K1 := K - 1
  have hKeq : K1 + 1 = K := by omega
  nlinarith

private theorem pow_le_mul_countP_phpSatPairs {n K d : ℕ} (hd : 0 < d) :
    ∀ (t : ℕ) {P : Finset (Fin (n + 1))} {H : Finset (Fin n)}
      {ls : List (Clause (Fin (n + 1) × Fin n))},
      P.card = H.card + 1 → t + 3 ≤ H.card → P.card * H.card ≤ K * d →
      9 * d ≤ 2 * (H.card - t) ^ 2 →
      OntoFPHPDeriv P H ls → Clause.empty ∈ ls →
      K ^ t ≤ (K - 1) ^ t * ls.countP (fun C => decide (d ≤ (phpSatPairs P H C).card))
  | 0, P, H, ls, hP, htH, _, hdH, h, hempty => by
    obtain ⟨C, hC, hwide⟩ := exists_le_card_phpSatPairs hP (by omega) h hempty
    rw [Nat.sub_zero] at hdH
    have hdc : d ≤ (phpSatPairs P H C).card := by omega
    have hpos : 0 < ls.countP (fun C => decide (d ≤ (phpSatPairs P H C).card)) :=
      List.countP_pos_iff.2 ⟨C, hC, by simpa using hdc⟩
    simpa using hpos
  | t + 1, P, H, ls, hP, htH, hK, hdH, h, hempty => by
    have hHpos : 0 < H.card := by omega
    have hPpos : 0 < P.card := by omega
    obtain ⟨i₀, hi₀, j₀, hj₀, ls', h', hempty', hstep⟩ :=
      exists_restrict_countP_phpSatPairs (Finset.card_pos.1 hPpos) (Finset.card_pos.1 hHpos)
        hd hK h hempty
    have hP' : (P.erase i₀).card = (H.erase j₀).card + 1 := by
      rw [Finset.card_erase_of_mem hi₀, Finset.card_erase_of_mem hj₀]; omega
    have htH' : t + 3 ≤ (H.erase j₀).card := by
      rw [Finset.card_erase_of_mem hj₀]; omega
    have hK' : (P.erase i₀).card * (H.erase j₀).card ≤ K * d :=
      (Nat.mul_le_mul Finset.card_erase_le Finset.card_erase_le).trans hK
    have hdH' : 9 * d ≤ 2 * ((H.erase j₀).card - t) ^ 2 := by
      rw [Finset.card_erase_of_mem hj₀, Nat.sub_sub, add_comm]
      exact hdH
    have ih := pow_le_mul_countP_phpSatPairs hd t hP' htH' hK' hdH' h' hempty'
    calc K ^ (t + 1) = K ^ t * K := pow_succ K t
      _ ≤ (K - 1) ^ t *
            ls'.countP (fun C => decide (d ≤ (phpSatPairs (P.erase i₀) (H.erase j₀) C).card)) * K :=
          Nat.mul_le_mul_right K ih
      _ = (K - 1) ^ t *
            (K * ls'.countP
              (fun C => decide (d ≤ (phpSatPairs (P.erase i₀) (H.erase j₀) C).card))) :=
          by ring
      _ ≤ (K - 1) ^ t *
            ((K - 1) * ls.countP (fun C => decide (d ≤ (phpSatPairs P H C).card))) :=
          Nat.mul_le_mul_left _ hstep
      _ = (K - 1) ^ (t + 1) * ls.countP (fun C => decide (d ≤ (phpSatPairs P H C).card)) := by ring

private theorem mul_le_twelve_mul_div {n : ℕ} (hn : 8 ≤ n) :
    (n + 1) * n ≤ 12 * (2 * (n - n / 3) ^ 2 / 9) := by
  rcases lt_or_ge n 12 with hn12 | hn12
  · rcases (by omega : n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11) with rfl | rfl | rfl | rfl <;> decide
  · set m := n - n / 3
    have hm : 2 * n ≤ 3 * m := by omega
    have hsq : 4 * n ^ 2 ≤ 9 * m ^ 2 := by nlinarith
    set d := 2 * m ^ 2 / 9
    have hd : 2 * m ^ 2 ≤ 9 * d + 8 := by omega
    nlinarith

/-- **Kullmann's lower bound for `PHP_n ∪ B⁻(PHP_n)`** [Kullmann 1999, Theorem 2 / Lemma 9.4]:
for all `n`, every resolution proof of `PHP_n ∪ B⁻(PHP_n)` has size at least `2 ^ (n / 24)`. -/
theorem kullmann_sizeRes_PHP_union_blocked (n : ℕ) :
    (2 ^ (n / 24) : ENat) ≤ sizeRes (PHP n ∪ blockedSetMinus (PHP n)) := by
  by_cases htop : sizeRes (PHP n ∪ blockedSetMinus (PHP n)) = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨N, hNeq, hproof⟩ := exists_resProof_of_sizeRes_lt_top (lt_top_iff_ne_top.2 htop)
    suffices hle : 2 ^ (n / 24) ≤ N by rw [← hNeq]; exact_mod_cast hle
    rcases lt_or_ge n 24 with hn | hn
    · have hdiv : n / 24 = 0 := Nat.div_eq_of_lt hn
      rw [hdiv, pow_zero]
      obtain ⟨_, hderiv, _⟩ := resProof_iff.1 hproof
      exact hderiv.pos
    · obtain ⟨Θ, m, hm_le, hΘ, hemptyΘ⟩ := exists_weakeningFree_resProof hproof
      have hRelEq : CNF.relabel (phpMap n) (phpMap_injective n)
          (PHPGrid n ∪ blockedSetMinus (PHPGrid n)) = PHP n ∪ blockedSetMinus (PHP n) := by
        rw [CNF.relabel_union, relabel_PHPGrid, relabel_blockedSetMinus, relabel_PHPGrid]
      rw [← hRelEq] at hΘ
      obtain ⟨Δ, hΔ, hΘeq⟩ := resDerivNoWeak_pullback (phpMap n) (phpMap_injective n) hΘ
      have hemptyΔ : Clause.empty ∈ Δ := by
        rw [hΘeq, CNF.mem_relabel] at hemptyΘ
        obtain ⟨C, hC, hCeq⟩ := hemptyΘ
        have hCe : C = Clause.empty := Clause.relabel_injective (phpMap n) (phpMap_injective n)
          (hCeq.trans (by ext l; simp [Clause.lits_relabel]))
        exact hCe ▸ hC
      obtain ⟨ls, hls, hlen, hmem⟩ := ontoFPHPDeriv_of_resDerivNoWeak hΔ
      have hemptyLs : Clause.empty ∈ ls := by
        rcases hmem Clause.empty hemptyΔ with hBase | hIn
        · exfalso
          have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
          exact not_isOntoFPHPClause_empty Finset.univ_nonempty Finset.univ_nonempty hBase
        · exact hIn
      set d := 2 * (n - n / 3) ^ 2 / 9
      have hd : 0 < d := by
        have : 16 ≤ n - n / 3 := by omega
        have : 512 ≤ 2 * (n - n / 3) ^ 2 := by nlinarith
        omega
      have hpow := pow_le_mul_countP_phpSatPairs (K := 12) hd (n / 3) (by simp)
        (by simp; omega) (by simpa using mul_le_twelve_mul_div (by omega))
        (by simpa using Nat.mul_div_le (2 * (n - n / 3) ^ 2) 9) hls hemptyLs
      have hpow' : 12 ^ (n / 3) ≤ 11 ^ (n / 3) * N :=
        hpow.trans (Nat.mul_le_mul_left _ (List.countP_le_length.trans (hlen.trans hm_le)))
      set k := n / 24
      have h8k : 8 * k ≤ n / 3 := by omega
      obtain ⟨r, hr⟩ : ∃ r, n / 3 = 8 * k + r := ⟨n / 3 - 8 * k, by omega⟩
      have h2 : 2 * 11 ^ 8 ≤ 12 ^ 8 := by decide
      have h2k : 2 ^ k * (11 ^ 8) ^ k ≤ (12 ^ 8) ^ k := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left h2 k
      have hle : 2 ^ k * 11 ^ (n / 3) ≤ 12 ^ (n / 3) := by
        calc 2 ^ k * 11 ^ (n / 3) = 2 ^ k * (11 ^ 8) ^ k * 11 ^ r := by
              rw [hr, pow_add, pow_mul, mul_assoc]
          _ ≤ (12 ^ 8) ^ k * 12 ^ r := Nat.mul_le_mul h2k (Nat.pow_le_pow_left (by decide) r)
          _ = 12 ^ (n / 3) := by rw [hr, pow_add, pow_mul]
      have hpos : 0 < 11 ^ (n / 3) := Nat.pow_pos (by decide)
      exact Nat.le_of_mul_le_mul_right (hle.trans (hpow'.trans_eq (mul_comm _ _))) hpos

/-- **Kullmann's `GER⁻` lower bound on `PHP_n`**: for all `n ≥ 1`,
`2 ^ (n / 24) ≤ sizeGERMinus (PHP n)`. -/
theorem kullmann_sizeGERMinus_PHP {n : ℕ} (hn : 1 ≤ n) :
    (2 ^ (n / 24) : ENat) ≤ sizeGERMinus (PHP n) := by
  calc (2 ^ (n / 24) : ENat)
      ≤ sizeRes (PHP n ∪ blockedSetMinus (PHP n)) := kullmann_sizeRes_PHP_union_blocked n
    _ ≤ sizeBCMinus (PHP n) := lemma33_sizeRes_le_sizeBCMinus (PHP n)
    _ = sizeGERMinus (PHP n) := (lemma32_sizeGERMinus_eq (kernel_PHP hn)).symm

end Papers.lipics_itcs_2023_101
