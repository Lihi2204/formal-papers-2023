module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. A. Kurdachenko, O. O. Pypka, M. M.
   Semko, "Automorphism groups of some 3-dimensional Leibniz algebras", arXiv:2305.00592 (v1),
   https://arxiv.org/abs/2305.00592v1. Original paper copyright (c) 2023 L. A. Kurdachenko,
   O. O. Pypka, M. M. Semko, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Cohomology
public import Papers.arxiv_2305_00592.Defs

/-!
# Preliminary Structure Theory and Submodule Invariants of `Lei1` and `Lei2`

This module formalizes the Section 1–2 preliminary notions and invariance lemmas from
L. A. Kurdachenko, O. O. Pypka, and M. M. Semko, *Automorphism groups of some 3-dimensional
Leibniz algebras* (`main.tex`, lines 42–143, `arXiv:2305.00592v1`),
together with the structural invariants of `Lei1 F` and `Lei2 F`.

## Main declarations

- `hypercenter`, `hypocenter`, `HasNilpotencyClass`, `nilpotencyClass`,
  `nilpotencyClass_eq_of_hasNilpotencyClass`, `leftAnnihilatorIn`, `rightAnnihilatorIn`,
  `annihilatorIn`, `annihilatorIdeal`, `IsAutInvariant`, `centralizerSubmodule`,
  `centralizerQuotientSet`, `centralizerQuotient`: transfinite series terminals, nilpotency class,
  one-sided and two-sided annihilators, and automorphism centralizers.
- `aut_map_centers_and_derived`, `aut_map_transfinite_central_series`,
  `end_map_gammaSeries_and_hypocenter_le`, `normal_centralizers_of_autInvariant`: Lemmas 2.1–2.4
  (–).
- `Lei3.exists_endomorphism_add_not_map_lie`: failure of additive closure of endomorphisms over
  every field `F`.
- `Lei1.leibnizKernel_eq`, `Lei1.leftCenter_eq`, `Lei1.derived_eq`, `Lei1.rightCenter_eq`,
  `Lei1.center_eq`, `Lei1.gammaSeries_three_eq`, `Lei1.hasNilpotencyClass_three`,
  `Lei1.nilpotencyClass_eq`: invariants and nilpotency class `3` of `Lei1 F`.
- `Lei2.leibnizKernel_eq`, `Lei2.derived_eq`, `Lei2.leftCenter_eq`, `Lei2.rightCenter_eq`,
  `Lei2.center_eq`, `Lei2.hasNilpotencyClass_two`, `Lei2.nilpotencyClass_eq`, `Lei2.idealA`,
  `Lei2.idealB`, `Lei2.idealAEquivCyclic`, `Lei2.isCompl_idealA_idealB`: invariants, nilpotency
  class `2`, and direct-sum decomposition of `Lei2 F`.

## Source correspondence

- `main.tex`, line 49 (`arXiv:2305.00592v1`):
  `Lei3.exists_endomorphism_add_not_map_lie`.
- `main.tex`, lines 74–94 (`arXiv:2305.00592v1`):
  `hypercenter`, `hypocenter`, `HasNilpotencyClass`, `nilpotencyClass`, `leftAnnihilatorIn`,
  `rightAnnihilatorIn`, `annihilatorIn`, `annihilatorIdeal`.
- `main.tex`, lines 96–108 (`arXiv:2305.00592v1`):
  invariants and decompositions of `Lei1` and `Lei2`.
- `main.tex`, – (`arXiv:2305.00592v1`):
  `aut_map_centers_and_derived`, `aut_map_transfinite_central_series`,
  `end_map_gammaSeries_and_hypocenter_le`, `normal_centralizers_of_autInvariant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00592

universe u v

/-! ### Transfinite terminals, nilpotency class, annihilators, and automorphism centralizers -/

section GeneralTheory

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- The upper hypercenter `ζ_∞(L) = ⨆ ν, ζ_ν(L)` as a two-sided ideal of `L`. -/
noncomputable def hypercenter : LeftLeibnizIdeal R L :=
  ⨆ ν : Ordinal.{v}, LeftLeibnizAlgebra.upperCentralSeries R L ν

theorem hypercenter_def :
    hypercenter R L = ⨆ ν : Ordinal.{v}, LeftLeibnizAlgebra.upperCentralSeries R L ν := rfl

/-- The lower hypocenter `γ_∞(L) = ⨅ ν, γ_ν(L)` as an `R`-submodule of `L`. -/
noncomputable def hypocenter : Submodule R L :=
  ⨅ ν : Ordinal.{v}, LeftLeibnizAlgebra.lowerCentralSeries R L ν

theorem hypocenter_def :
    hypocenter R L = ⨅ ν : Ordinal.{v}, LeftLeibnizAlgebra.lowerCentralSeries R L ν := rfl

/-- `L` is nilpotent of exact nilpotency class `c`: `γ_{c + 1}(L) = ⊥` and `γ_c(L) ≠ ⊥`. -/
def HasNilpotencyClass (c : ℕ) : Prop :=
  LeftLeibnizAlgebra.lowerCentralSeries R L ((c + 1 : ℕ) : Ordinal.{v}) = ⊥ ∧
    LeftLeibnizAlgebra.lowerCentralSeries R L (c : Ordinal.{v}) ≠ ⊥

theorem hasNilpotencyClass_iff {c : ℕ} :
    HasNilpotencyClass R L c ↔
      LeftLeibnizAlgebra.lowerCentralSeries R L ((c + 1 : ℕ) : Ordinal.{v}) = ⊥ ∧
        LeftLeibnizAlgebra.lowerCentralSeries R L (c : Ordinal.{v}) ≠ ⊥ := Iff.rfl

/-- Nilpotency class `ncl(L) = inf {c : ℕ | γ_{c + 1}(L) = ⊥}`. -/
noncomputable def nilpotencyClass : ℕ :=
  sInf {c : ℕ | LeftLeibnizAlgebra.lowerCentralSeries R L ((c + 1 : ℕ) : Ordinal.{v}) = ⊥}

/-- If `L` has nilpotency class `c`, then `nilpotencyClass R L = c`. -/
theorem nilpotencyClass_eq_of_hasNilpotencyClass {c : ℕ}
    (h : HasNilpotencyClass R L c) : nilpotencyClass R L = c := by
  refine le_antisymm (Nat.sInf_le h.1) (le_csInf ⟨c, h.1⟩ fun k hk ↦ ?_)
  by_contra hlt
  have hk1 : ((k + 1 : ℕ) : Ordinal.{v}) ≤ (c : Ordinal.{v}) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
  have hle := (LeftLeibnizAlgebra.lowerDCentralSeries_antitone L
    (LeftLeibnizAlgebra.adSubalgebra R L) hk1).trans (le_of_eq hk)
  exact h.2 (eq_bot_iff.mpr hle)

/-- Left annihilator `Ann_H^{left}(M) = {a ∈ H | ∀ m ∈ M, ⁅a, m⁆ = 0}` in subalgebra `H`. -/
def leftAnnihilatorIn (H : LeftLeibnizSubalgebra R L) (M : Set L) :
    LeftLeibnizSubalgebra R L where
  carrier := {a ∈ H | ∀ m ∈ M, ⁅a, m⁆ = 0}
  zero_mem' := ⟨H.zero_mem, fun _ _ ↦ LeftLeibnizRing.zero_lie _⟩
  add_mem' ha hb := ⟨H.add_mem ha.1 hb.1, fun m hm ↦ by
    rw [LeftLeibnizRing.add_lie, ha.2 m hm, hb.2 m hm, add_zero]⟩
  smul_mem' r _ ha := ⟨H.smul_mem r ha.1, fun m hm ↦ by
    rw [LeftLeibnizAlgebra.smul_lie, ha.2 m hm, smul_zero]⟩
  lie_mem' {a b} ha hb := ⟨H.lie_mem ha.1 hb.1, fun m hm ↦ by
    have h := LeftLeibnizRing.leibniz_lie a b m
    rw [hb.2 m hm, ha.2 m hm, LeftLeibnizRing.lie_zero, LeftLeibnizRing.lie_zero, add_zero] at h
    exact h.symm⟩

@[simp, grind =] theorem mem_leftAnnihilatorIn {H : LeftLeibnizSubalgebra R L} {M : Set L} {a : L} :
    a ∈ leftAnnihilatorIn R L H M ↔ a ∈ H ∧ ∀ m ∈ M, ⁅a, m⁆ = 0 := Iff.rfl

/-- Right annihilator `Ann_H^{right}(M) = {a ∈ H | ∀ m ∈ M, ⁅m, a⁆ = 0}` in subalgebra `H`. -/
def rightAnnihilatorIn (H : LeftLeibnizSubalgebra R L) (M : Set L) :
    LeftLeibnizSubalgebra R L where
  carrier := {a ∈ H | ∀ m ∈ M, ⁅m, a⁆ = 0}
  zero_mem' := ⟨H.zero_mem, fun _ _ ↦ LeftLeibnizRing.lie_zero _⟩
  add_mem' ha hb := ⟨H.add_mem ha.1 hb.1, fun m hm ↦ by
    rw [LeftLeibnizRing.lie_add, ha.2 m hm, hb.2 m hm, add_zero]⟩
  smul_mem' r _ ha := ⟨H.smul_mem r ha.1, fun m hm ↦ by
    rw [LeftLeibnizAlgebra.lie_smul, ha.2 m hm, smul_zero]⟩
  lie_mem' {a b} ha hb := ⟨H.lie_mem ha.1 hb.1, fun m hm ↦ by
    have h := LeftLeibnizRing.leibniz_lie m a b
    rw [ha.2 m hm, hb.2 m hm, LeftLeibnizRing.zero_lie, LeftLeibnizRing.lie_zero, add_zero] at h
    exact h⟩

@[simp, grind =] theorem mem_rightAnnihilatorIn {H : LeftLeibnizSubalgebra R L} {M : Set L}
    {a : L} : a ∈ rightAnnihilatorIn R L H M ↔ a ∈ H ∧ ∀ m ∈ M, ⁅m, a⁆ = 0 := Iff.rfl

/-- Two-sided annihilator `Ann_H(M) = Ann_H^{left}(M) ⊓ Ann_H^{right}(M)` in subalgebra `H`. -/
def annihilatorIn (H : LeftLeibnizSubalgebra R L) (M : Set L) : LeftLeibnizSubalgebra R L :=
  leftAnnihilatorIn R L H M ⊓ rightAnnihilatorIn R L H M

/-- Two-sided annihilator `Ann_L(I)` of a two-sided ideal `I`, bundled as a two-sided ideal. -/
def annihilatorIdeal (I : LeftLeibnizIdeal R L) : LeftLeibnizIdeal R L where
  carrier := {a : L | (∀ m ∈ I, ⁅a, m⁆ = 0) ∧ (∀ m ∈ I, ⁅m, a⁆ = 0)}
  zero_mem' := ⟨fun _ _ ↦ LeftLeibnizRing.zero_lie _, fun _ _ ↦ LeftLeibnizRing.lie_zero _⟩
  add_mem' ha hb :=
    ⟨fun m hm ↦ by rw [LeftLeibnizRing.add_lie, ha.1 m hm, hb.1 m hm, add_zero],
     fun m hm ↦ by rw [LeftLeibnizRing.lie_add, ha.2 m hm, hb.2 m hm, add_zero]⟩
  smul_mem' r _ ha :=
    ⟨fun m hm ↦ by rw [LeftLeibnizAlgebra.smul_lie, ha.1 m hm, smul_zero],
     fun m hm ↦ by rw [LeftLeibnizAlgebra.lie_smul, ha.2 m hm, smul_zero]⟩
  lie_mem_left' {a y} ha :=
    ⟨fun m hm ↦ by
      have h := LeftLeibnizRing.leibniz_lie a y m
      rw [ha.1 _ (I.lie_mem_right hm), ha.1 m hm, LeftLeibnizRing.lie_zero, add_zero] at h
      exact h.symm,
     fun m hm ↦ by
      have h := LeftLeibnizRing.leibniz_lie m a y
      rw [ha.2 m hm, LeftLeibnizRing.zero_lie, zero_add, ha.1 _ (I.lie_mem_left hm)] at h
      exact h⟩
  lie_mem_right' {x a} ha :=
    ⟨fun m hm ↦ by
      have h := LeftLeibnizRing.leibniz_lie x a m
      rw [ha.1 m hm, LeftLeibnizRing.lie_zero, ha.1 _ (I.lie_mem_right hm), add_zero] at h
      exact h.symm,
     fun m hm ↦ by
      have h := LeftLeibnizRing.leibniz_lie m x a
      rw [ha.2 _ (I.lie_mem_left hm), ha.2 m hm, LeftLeibnizRing.lie_zero, add_zero] at h
      exact h⟩

/-- A submodule `M` of `L` is automorphism-invariant if `f(M) = M` for every `f ∈ Aut(L)`. -/
def IsAutInvariant (M : Submodule R L) : Prop :=
  ∀ f : LeftLeibnizAlgebra.Aut R L, M.map (f : L →ₗ[R] L) = M

theorem isAutInvariant_def (M : Submodule R L) :
    IsAutInvariant R L M ↔ ∀ f : LeftLeibnizAlgebra.Aut R L, M.map (f : L →ₗ[R] L) = M := Iff.rfl

/-- Pointwise stabilizer `C_G(M) = {f ∈ Aut(L) | ∀ x ∈ M, f x = x}` of a submodule `M`. -/
def centralizerSubmodule (M : Submodule R L) : Subgroup (LeftLeibnizAlgebra.Aut R L) where
  carrier := {f | ∀ x ∈ M, f x = x}
  one_mem' _ _ := rfl
  mul_mem' {f g} hf hg x hx := by
    change f (g x) = x
    rw [hg x hx, hf x hx]
  inv_mem' {f} hf x hx := by
    change f.symm x = x
    exact f.injective (by rw [f.apply_symm_apply, hf x hx])

@[simp, grind =] theorem mem_centralizerSubmodule {M : Submodule R L}
    {f : LeftLeibnizAlgebra.Aut R L} :
    f ∈ centralizerSubmodule R L M ↔ ∀ x ∈ M, f x = x := Iff.rfl

/-- Subset `{f ∈ Aut(L) | ∀ x : L, f x - x ∈ M}` centralizing `L` modulo `M`. -/
def centralizerQuotientSet (M : Submodule R L) : Set (LeftLeibnizAlgebra.Aut R L) :=
  {f | ∀ x : L, f x - x ∈ M}

/-- Quotient centralizer `C_G(L/M) = {f ∈ Aut(L) | ∀ x : L, f x - x ∈ M}` for an
automorphism-invariant submodule `M`. -/
def centralizerQuotient (M : Submodule R L) (hM : IsAutInvariant R L M) :
    Subgroup (LeftLeibnizAlgebra.Aut R L) where
  carrier := centralizerQuotientSet R L M
  one_mem' x := by
    change x - x ∈ M
    rw [sub_self]
    exact M.zero_mem
  mul_mem' {f g} hf hg x := by
    change f (g x) - x ∈ M
    have heq : f (g x) - x = f (g x - x) + (f x - x) := by rw [map_sub]; abel
    rw [heq]
    have h1 : f (g x - x) ∈ M.map (f : L →ₗ[R] L) := Submodule.mem_map_of_mem (hg x)
    rw [hM f] at h1
    exact M.add_mem h1 (hf x)
  inv_mem' {f} hf x := by
    change f.symm x - x ∈ M
    have h1 : f.symm (f x - x) ∈ M.map (f.symm : L →ₗ[R] L) := Submodule.mem_map_of_mem (hf x)
    rw [hM f.symm] at h1
    have heq : f.symm x - x = -f.symm (f x - x) := by
      have hff : f.symm (f x) = x := f.symm_apply_apply x
      rw [map_sub, hff]
      abel
    rw [heq]
    exact M.neg_mem h1

@[simp, grind =] theorem mem_centralizerQuotient {M : Submodule R L} {hM : IsAutInvariant R L M}
    {f : LeftLeibnizAlgebra.Aut R L} :
    f ∈ centralizerQuotient R L M hM ↔ ∀ x : L, f x - x ∈ M := Iff.rfl

end GeneralTheory

/-! ### Lemmas 2.1–2.4 (–) -/

section InvarianceLemmas

/-- Lemma 2.1: Over any field `F`, every automorphism of `L` preserves the left
center, right center, two-sided center, and derived submodule `[L, L]`. -/
theorem aut_map_centers_and_derived (F : Type u) [Field F] (L : Type v) [LeftLeibnizRing L]
    [LeftLeibnizAlgebra F L] (f : LeftLeibnizAlgebra.Aut F L) :
    (LeftLeibnizAlgebra.leftCenter F L).toSubmodule.map (f : L →ₗ[F] L) =
        (LeftLeibnizAlgebra.leftCenter F L).toSubmodule ∧
      (LeftLeibnizAlgebra.rightCenter F L).toSubmodule.map (f : L →ₗ[F] L) =
        (LeftLeibnizAlgebra.rightCenter F L).toSubmodule ∧
      (LeftLeibnizAlgebra.center F L).toSubmodule.map (f : L →ₗ[F] L) =
        (LeftLeibnizAlgebra.center F L).toSubmodule ∧
      (LeftLeibnizAlgebra.bracketSubmodule F L ⊤ ⊤).map (f : L →ₗ[F] L) =
        LeftLeibnizAlgebra.bracketSubmodule F L ⊤ ⊤ := by
  refine ⟨LeftLeibnizAlgebra.map_leftCenter_toSubmodule f,
    LeftLeibnizAlgebra.map_rightCenter_toSubmodule f,
    LeftLeibnizAlgebra.map_center_toSubmodule f, ?_⟩
  rw [← LeftLeibnizAlgebra.derivedIdeal_toSubmodule]
  exact LeftLeibnizAlgebra.map_derivedIdeal_toSubmodule f

/-- Lemma 2.2: Over any field `F`, every automorphism of `L` preserves all terms of
the transfinite upper and lower central series together with the hypercenter and hypocenter. -/
theorem aut_map_transfinite_central_series (F : Type u) [Field F] (L : Type v) [LeftLeibnizRing L]
    [LeftLeibnizAlgebra F L] (f : LeftLeibnizAlgebra.Aut F L) :
    (∀ α : Ordinal.{v},
      (LeftLeibnizAlgebra.upperCentralSeries F L α).toSubmodule.map (f : L →ₗ[F] L) =
        (LeftLeibnizAlgebra.upperCentralSeries F L α).toSubmodule ∧
      (LeftLeibnizAlgebra.lowerCentralSeries F L α).map (f : L →ₗ[F] L) =
        LeftLeibnizAlgebra.lowerCentralSeries F L α) ∧
      (hypercenter F L).toSubmodule.map (f : L →ₗ[F] L) = (hypercenter F L).toSubmodule ∧
      (hypocenter F L).map (f : L →ₗ[F] L) = hypocenter F L := by
  have hseries : ∀ α : Ordinal.{v},
      (LeftLeibnizAlgebra.upperCentralSeries F L α).toSubmodule.map (f : L →ₗ[F] L) =
        (LeftLeibnizAlgebra.upperCentralSeries F L α).toSubmodule ∧
      (LeftLeibnizAlgebra.lowerCentralSeries F L α).map (f : L →ₗ[F] L) =
        LeftLeibnizAlgebra.lowerCentralSeries F L α := fun α ↦
    ⟨LeftLeibnizAlgebra.map_upperCentralSeries_toSubmodule f α,
      LeftLeibnizAlgebra.map_lowerCentralSeries f α⟩
  have hhyper_le : ∀ g : LeftLeibnizAlgebra.Aut F L,
      hypercenter F L ≤ (hypercenter F L).comap g.toLeibnizHom := fun g ↦
    iSup_le fun α x hx ↦ by
      have hmem : g x ∈ (LeftLeibnizAlgebra.upperCentralSeries F L α).toSubmodule.map
          (g : L →ₗ[F] L) := Submodule.mem_map_of_mem hx
      rw [LeftLeibnizAlgebra.map_upperCentralSeries_toSubmodule g α] at hmem
      exact le_iSup (fun ν ↦ LeftLeibnizAlgebra.upperCentralSeries F L ν) α hmem
  have hhyper : (hypercenter F L).toSubmodule.map (f : L →ₗ[F] L) =
      (hypercenter F L).toSubmodule := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hhyper_le f hx
    · intro y hy
      refine ⟨f.symm y, hhyper_le f.symm hy, f.apply_symm_apply y⟩
  have hhypo : (hypocenter F L).map (f : L →ₗ[F] L) = hypocenter F L := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      change x ∈ ⨅ ν : Ordinal.{v}, LeftLeibnizAlgebra.lowerCentralSeries F L ν at hx
      change f x ∈ ⨅ ν : Ordinal.{v}, LeftLeibnizAlgebra.lowerCentralSeries F L ν
      rw [Submodule.mem_iInf] at hx ⊢
      intro α
      have hmem : f x ∈ (LeftLeibnizAlgebra.lowerCentralSeries F L α).map (f : L →ₗ[F] L) :=
        Submodule.mem_map_of_mem (hx α)
      rwa [LeftLeibnizAlgebra.map_lowerCentralSeries f α] at hmem
    · intro y hy
      refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
      change y ∈ ⨅ ν : Ordinal.{v}, LeftLeibnizAlgebra.lowerCentralSeries F L ν at hy
      change f.symm y ∈ ⨅ ν : Ordinal.{v}, LeftLeibnizAlgebra.lowerCentralSeries F L ν
      rw [Submodule.mem_iInf] at hy ⊢
      intro α
      have hmem : f.symm y ∈
          (LeftLeibnizAlgebra.lowerCentralSeries F L α).map (f.symm : L →ₗ[F] L) :=
        Submodule.mem_map_of_mem (hy α)
      rwa [LeftLeibnizAlgebra.map_lowerCentralSeries f.symm α] at hmem
  exact ⟨hseries, hhyper, hhypo⟩

/-- Lemma 2.3: Over any field `F`, every endomorphism of `L` maps each term of the
transfinite lower central series and the hypocenter into itself. -/
theorem end_map_gammaSeries_and_hypocenter_le (F : Type u) [Field F] (L : Type v)
    [LeftLeibnizRing L] [LeftLeibnizAlgebra F L] (f : LeibnizHom F L L) :
    (∀ α : Ordinal.{v},
      (LeftLeibnizAlgebra.lowerCentralSeries F L α).map f.toLinearMap ≤
        LeftLeibnizAlgebra.lowerCentralSeries F L α) ∧
      (hypocenter F L).map f.toLinearMap ≤ hypocenter F L := by
  have hgamma : ∀ α : Ordinal.{v},
      (LeftLeibnizAlgebra.lowerCentralSeries F L α).map f.toLinearMap ≤
        LeftLeibnizAlgebra.lowerCentralSeries F L α := by
    intro α
    induction α using Ordinal.limitRecOn with
    | zero =>
      rw [LeftLeibnizAlgebra.lowerCentralSeries_zero]
      exact le_top
    | add_one μ ih =>
      by_cases hμ : μ = 0
      · subst hμ
        rw [zero_add, LeftLeibnizAlgebra.lowerCentralSeries_one]
        exact le_top
      · have h1 : (1 : Ordinal.{v}) ≤ μ := Order.one_le_iff_ne_zero.mpr hμ
        rw [LeftLeibnizAlgebra.lowerCentralSeries_add_one h1,
          LeftLeibnizAlgebra.map_bracketSubmodule]
        exact LeftLeibnizAlgebra.bracketSubmodule_mono le_top ih
    | limit o ho ih =>
      rw [LeftLeibnizAlgebra.lowerCentralSeries_def,
        LeftLeibnizAlgebra.lowerDCentralSeries_limit L (LeftLeibnizAlgebra.adSubalgebra F L) ho]
      exact le_iInf fun μ ↦ (Submodule.map_mono (iInf_le _ μ)).trans (ih μ.1 μ.2)
  refine ⟨hgamma, ?_⟩
  rw [hypocenter_def]
  exact le_iInf fun α ↦ (Submodule.map_mono (iInf_le _ α)).trans (hgamma α)

/-- Lemma 2.4: Over any field `F`, if `A` is an automorphism-invariant subalgebra
of `L`, then `centralizerSubmodule F L A.toSubmodule` and
`centralizerQuotient F L A.toSubmodule hA` are normal subgroups of `Aut(L)`. -/
theorem normal_centralizers_of_autInvariant (F : Type u) [Field F] (L : Type v)
    [LeftLeibnizRing L] [LeftLeibnizAlgebra F L] (A : LeftLeibnizSubalgebra F L)
    (hA : IsAutInvariant F L A.toSubmodule) :
    (centralizerSubmodule F L A.toSubmodule).Normal ∧
      (centralizerQuotient F L A.toSubmodule hA).Normal := by
  refine ⟨⟨fun f hf g x hx ↦ ?_⟩, ⟨fun f hf g x ↦ ?_⟩⟩
  · have hg : g.symm x ∈ A.toSubmodule := by
      have hmem : g.symm x ∈ A.toSubmodule.map (g.symm : L →ₗ[F] L) := Submodule.mem_map_of_mem hx
      rwa [hA g.symm] at hmem
    change g (f (g.symm x)) = x
    rw [hf _ hg, g.apply_symm_apply]
  · have hfg : f (g.symm x) - g.symm x ∈ A.toSubmodule := hf (g.symm x)
    have hmem : g (f (g.symm x) - g.symm x) ∈ A.toSubmodule.map (g : L →ₗ[F] L) :=
      Submodule.mem_map_of_mem hfg
    rw [hA g] at hmem
    change g (f (g.symm x)) - x ∈ A.toSubmodule
    have heq : g (f (g.symm x)) - x = g (f (g.symm x) - g.symm x) := by
      rw [map_sub, g.apply_symm_apply]
    rwa [heq]

end InvarianceLemmas

/-! ### Non-additivity of endomorphisms on `Lei3` -/

namespace Lei3

/-- Over every field `F` (including characteristic `2`), there exist two left Leibniz endomorphisms
`f₁, f₂ : LeibnizHom F (Lei3 F) (Lei3 F)` whose linear sum does not preserve the Leibniz bracket. -/
theorem exists_endomorphism_add_not_map_lie (F : Type u) [Field F] :
    ∃ f₁ f₂ : LeibnizHom F (Lei3 F) (Lei3 F),
      ¬ ∀ x y : Lei3 F,
        (f₁.toLinearMap + f₂.toLinearMap) ⁅x, y⁆ =
          ⁅(f₁.toLinearMap + f₂.toLinearMap) x, (f₁.toLinearMap + f₂.toLinearMap) y⁆ := by
  let f₂ : LeibnizHom F (Lei3 F) (Lei3 F) :=
    { toFun := fun x ↦ ⟨x.c₁, -x.c₁, 0⟩
      map_add' := fun x y ↦ by
        ext <;> simp only [add_c₁, add_c₂, add_c₃, neg_add_rev, add_zero]; abel
      map_smul' := fun r x ↦ by ext <;> simp
      map_lie' := fun x y ↦ by ext <;> simp }
  refine ⟨LeibnizHom.id, f₂, fun hlie ↦ ?_⟩
  have hc3 := congrArg c₃ (hlie a₁ a₂)
  simp only [LinearMap.add_apply, LeibnizHom.coe_toLinearMap, LeibnizHom.id_apply, f₂,
    LinearMap.coe_mk, AddHom.coe_mk, lie_a₁_a₂, add_c₃, a₃_c₃, add_zero, lie_c₃, add_c₁, add_c₂,
    a₁_c₁, zero_add, a₂_c₁, a₂_c₂, neg_zero, mul_one] at hc3
  exact one_ne_zero (α := F) (add_left_cancel (a := (1 : F)) (by rw [add_zero]; exact hc3.symm))

end Lei3

/-! ### Invariants of `Lei1 F` and `Lei2 F` -/

section ConcreteInvariants

private theorem mem_span_singleton_sup_iff {F : Type u} [Field F] {L : Type v} [AddCommGroup L]
    [Module F L] {v : L} {U : Submodule F L} {x : L} :
    x ∈ (F ∙ v) ⊔ U ↔ ∃ (r : F) (u : L), u ∈ U ∧ r • v + u = x := by
  rw [Submodule.mem_sup]
  refine ⟨fun ⟨y, hy, u, hu, h⟩ ↦ ?_, fun ⟨r, u, hu, h⟩ ↦
    ⟨r • v, Submodule.smul_mem _ r (Submodule.mem_span_singleton_self v), u, hu, h⟩⟩
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
  exact ⟨r, u, hu, h⟩

namespace Lei1

private theorem mem_span_a₂_sup_a₃_iff {F : Type u} [Field F] {z : Lei1 F} :
    z ∈ (F ∙ (a₂ : Lei1 F)) ⊔ (F ∙ (a₃ : Lei1 F)) ↔ z.c₁ = 0 := by
  refine ⟨fun hz ↦ ?_, fun h1 ↦ ?_⟩
  · obtain ⟨r, v, hv, rfl⟩ := mem_span_singleton_sup_iff.mp hz
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp
  · rw [show z = z.c₂ • a₂ + z.c₃ • a₃ by ext <;> simp [h1]]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₂))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₃))

private theorem mem_span_a₃_iff {F : Type u} [Field F] {z : Lei1 F} :
    z ∈ F ∙ (a₃ : Lei1 F) ↔ z.c₁ = 0 ∧ z.c₂ = 0 := by
  rw [Submodule.mem_span_singleton]
  exact ⟨by rintro ⟨r, rfl⟩; simp, fun ⟨h₁, h₂⟩ ↦ ⟨z.c₃, by ext <;> simp [h₁, h₂]⟩⟩

private theorem a₃_ne_zero (F : Type u) [Field F] : (a₃ : Lei1 F) ≠ 0 :=
  fun h ↦ one_ne_zero (α := F) (by simpa using congrArg (fun x : Lei1 F ↦ x.c₃) h)

/-- Over any field `F`, the Leibniz kernel of `Lei1 F` equals `F a₂ ⊔ F a₃`. -/
theorem leibnizKernel_eq (F : Type u) [Field F] :
    LeftLeibnizAlgebra.leibnizKernel F (Lei1 F) = (F ∙ (a₂ : Lei1 F)) ⊔ (F ∙ (a₃ : Lei1 F)) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [LeftLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    change ⁅x, x⁆ ∈ (F ∙ (a₂ : Lei1 F)) ⊔ (F ∙ (a₃ : Lei1 F))
    exact mem_span_a₂_sup_a₃_iff.mpr rfl
  · rw [Submodule.span_singleton_le_iff_mem, ← lie_a₁_a₁]
    exact LeftLeibnizAlgebra.lie_self_mem_leibnizKernel a₁
  · rw [Submodule.span_singleton_le_iff_mem]
    have h12 :
        ⁅(a₁ : Lei1 F) + a₂, (a₁ : Lei1 F) + a₂⁆ - ⁅(a₁ : Lei1 F), a₁⁆ = (a₃ : Lei1 F) := by
      ext <;> simp
    rw [← h12]
    exact Submodule.sub_mem _
      (LeftLeibnizAlgebra.lie_self_mem_leibnizKernel ((a₁ : Lei1 F) + a₂))
      (LeftLeibnizAlgebra.lie_self_mem_leibnizKernel (a₁ : Lei1 F))

/-- Over any field `F`, the left center of `Lei1 F` equals `F a₂ ⊔ F a₃`. -/
theorem leftCenter_eq (F : Type u) [Field F] :
    (LeftLeibnizAlgebra.leftCenter F (Lei1 F)).toSubmodule =
      (F ∙ (a₂ : Lei1 F)) ⊔ (F ∙ (a₃ : Lei1 F)) := by
  ext z
  rw [LeftLeibnizIdeal.mem_toSubmodule, LeftLeibnizAlgebra.mem_leftCenter_iff,
    mem_span_a₂_sup_a₃_iff]
  exact ⟨fun hz ↦ by simpa using congrArg c₂ (hz a₁), fun h1 x ↦ by ext <;> simp [h1]⟩

/-- Over any field `F`, the derived submodule `[Lei1 F, Lei1 F]` equals `F a₂ ⊔ F a₃`. -/
theorem derived_eq (F : Type u) [Field F] :
    LeftLeibnizAlgebra.bracketSubmodule F (Lei1 F) ⊤ ⊤ =
      (F ∙ (a₂ : Lei1 F)) ⊔ (F ∙ (a₃ : Lei1 F)) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]
    intro _ _ _ _
    exact mem_span_a₂_sup_a₃_iff.mpr rfl
  · rw [Submodule.span_singleton_le_iff_mem, ← lie_a₁_a₁]
    exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top
  · rw [Submodule.span_singleton_le_iff_mem, ← lie_a₁_a₂]
    exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top

/-- Over any field `F`, the right center of `Lei1 F` is spanned by `a₃`. -/
theorem rightCenter_eq (F : Type u) [Field F] :
    (LeftLeibnizAlgebra.rightCenter F (Lei1 F)).toSubmodule = F ∙ (a₃ : Lei1 F) := by
  ext z
  rw [LeftLeibnizSubalgebra.mem_toSubmodule, LeftLeibnizAlgebra.mem_rightCenter_iff,
    mem_span_a₃_iff]
  exact ⟨fun hz ↦ ⟨by simpa using congrArg c₂ (hz a₁), by simpa using congrArg c₃ (hz a₁)⟩,
    fun ⟨h₁, h₂⟩ x ↦ by ext <;> simp [h₁, h₂]⟩

/-- Over any field `F`, the two-sided center of `Lei1 F` is spanned by `a₃`. -/
theorem center_eq (F : Type u) [Field F] :
    (LeftLeibnizAlgebra.center F (Lei1 F)).toSubmodule = F ∙ (a₃ : Lei1 F) := by
  rw [LeftLeibnizAlgebra.center_toSubmodule_eq_inf, leftCenter_eq, rightCenter_eq]
  exact inf_eq_right.mpr le_sup_right

/-- Over any field `F`, the third term `γ₃(Lei1 F)` of the lower central series is `F ∙ a₃`. -/
theorem gammaSeries_three_eq (F : Type u) [Field F] :
    LeftLeibnizAlgebra.lowerCentralSeries F (Lei1 F) 3 = F ∙ (a₃ : Lei1 F) := by
  have h3 : (3 : Ordinal.{u}) = 2 + 1 := by norm_num
  have h12 : (1 : Ordinal.{u}) ≤ 2 := by norm_num
  rw [h3, LeftLeibnizAlgebra.lowerCentralSeries_add_one h12,
    LeftLeibnizAlgebra.lowerCentralSeries_two, LeftLeibnizAlgebra.derivedIdeal_toSubmodule,
    derived_eq]
  refine le_antisymm ?_ ?_
  · rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]
    intro x _ y hy
    exact mem_span_a₃_iff.mpr ⟨rfl, by simp [mem_span_a₂_sup_a₃_iff.mp hy]⟩
  · rw [Submodule.span_singleton_le_iff_mem, ← lie_a₁_a₂]
    exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self a₂))

/-- Over any field `F`, `Lei1 F` has nilpotency class `3`. -/
theorem hasNilpotencyClass_three (F : Type u) [Field F] :
    HasNilpotencyClass F (Lei1 F) 3 := by
  rw [hasNilpotencyClass_iff]
  have h4 : ((3 + 1 : ℕ) : Ordinal.{u}) = (3 : Ordinal.{u}) + 1 := rfl
  have h3 : ((3 : ℕ) : Ordinal.{u}) = 3 := rfl
  have h13 : (1 : Ordinal.{u}) ≤ 3 := by norm_num
  rw [h4, LeftLeibnizAlgebra.lowerCentralSeries_add_one h13, h3, gammaSeries_three_eq]
  refine ⟨?_, fun hbot ↦ a₃_ne_zero F ((Submodule.mem_bot F).mp
    (hbot ▸ Submodule.mem_span_singleton_self (a₃ : Lei1 F)))⟩
  rw [eq_bot_iff, LeftLeibnizAlgebra.bracketSubmodule_le_iff]
  intro x _ y hy
  obtain ⟨h₁, h₂⟩ := mem_span_a₃_iff.mp hy
  rw [Submodule.mem_bot]
  ext <;> simp [h₁, h₂]

/-- Over any field `F`, `nilpotencyClass F (Lei1 F) = 3`. -/
theorem nilpotencyClass_eq (F : Type u) [Field F] :
    nilpotencyClass F (Lei1 F) = 3 :=
  nilpotencyClass_eq_of_hasNilpotencyClass F (Lei1 F) (hasNilpotencyClass_three F)

end Lei1

namespace Lei2

private theorem mem_span_a₂_sup_a₃_iff {F : Type u} [Field F] {z : Lei2 F} :
    z ∈ (F ∙ (a₂ : Lei2 F)) ⊔ (F ∙ (a₃ : Lei2 F)) ↔ z.c₁ = 0 := by
  refine ⟨fun hz ↦ ?_, fun h1 ↦ ?_⟩
  · obtain ⟨r, v, hv, rfl⟩ := mem_span_singleton_sup_iff.mp hz
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp
  · rw [show z = z.c₂ • a₂ + z.c₃ • a₃ by ext <;> simp [h1]]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₂))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₃))

private theorem mem_span_a₃_iff {F : Type u} [Field F] {z : Lei2 F} :
    z ∈ F ∙ (a₃ : Lei2 F) ↔ z.c₁ = 0 ∧ z.c₂ = 0 := by
  rw [Submodule.mem_span_singleton]
  exact ⟨by rintro ⟨r, rfl⟩; simp, fun ⟨h₁, h₂⟩ ↦ ⟨z.c₃, by ext <;> simp [h₁, h₂]⟩⟩

/-- Over any field `F`, the Leibniz kernel of `Lei2 F` is spanned by `a₃`. -/
theorem leibnizKernel_eq (F : Type u) [Field F] :
    LeftLeibnizAlgebra.leibnizKernel F (Lei2 F) = F ∙ (a₃ : Lei2 F) := by
  refine le_antisymm ?_ ?_
  · rw [LeftLeibnizAlgebra.leibnizKernel_def, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    change ⁅x, x⁆ ∈ F ∙ (a₃ : Lei2 F)
    exact mem_span_a₃_iff.mpr ⟨rfl, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem, ← lie_a₁_a₁]
    exact LeftLeibnizAlgebra.lie_self_mem_leibnizKernel a₁

/-- Over any field `F`, the derived submodule `[Lei2 F, Lei2 F]` is spanned by `a₃`. -/
theorem derived_eq (F : Type u) [Field F] :
    LeftLeibnizAlgebra.bracketSubmodule F (Lei2 F) ⊤ ⊤ = F ∙ (a₃ : Lei2 F) := by
  refine le_antisymm ?_ ?_
  · rw [LeftLeibnizAlgebra.bracketSubmodule_le_iff]
    intro _ _ _ _
    exact mem_span_a₃_iff.mpr ⟨rfl, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem, ← lie_a₁_a₁]
    exact LeftLeibnizAlgebra.lie_mem_bracketSubmodule Submodule.mem_top Submodule.mem_top

/-- Over any field `F`, the left center of `Lei2 F` equals `F a₂ ⊔ F a₃`. -/
theorem leftCenter_eq (F : Type u) [Field F] :
    (LeftLeibnizAlgebra.leftCenter F (Lei2 F)).toSubmodule =
      (F ∙ (a₂ : Lei2 F)) ⊔ (F ∙ (a₃ : Lei2 F)) := by
  ext z
  rw [LeftLeibnizIdeal.mem_toSubmodule, LeftLeibnizAlgebra.mem_leftCenter_iff,
    mem_span_a₂_sup_a₃_iff]
  exact ⟨fun hz ↦ by simpa using congrArg c₃ (hz a₁), fun h1 x ↦ by ext <;> simp [h1]⟩

/-- Over any field `F`, the right center of `Lei2 F` equals `F a₂ ⊔ F a₃`. -/
theorem rightCenter_eq (F : Type u) [Field F] :
    (LeftLeibnizAlgebra.rightCenter F (Lei2 F)).toSubmodule =
      (F ∙ (a₂ : Lei2 F)) ⊔ (F ∙ (a₃ : Lei2 F)) := by
  ext z
  rw [LeftLeibnizSubalgebra.mem_toSubmodule, LeftLeibnizAlgebra.mem_rightCenter_iff,
    mem_span_a₂_sup_a₃_iff]
  exact ⟨fun hz ↦ by simpa using congrArg c₃ (hz a₁), fun h1 x ↦ by ext <;> simp [h1]⟩

/-- Over any field `F`, the two-sided center of `Lei2 F` equals `F a₂ ⊔ F a₃`. -/
theorem center_eq (F : Type u) [Field F] :
    (LeftLeibnizAlgebra.center F (Lei2 F)).toSubmodule =
      (F ∙ (a₂ : Lei2 F)) ⊔ (F ∙ (a₃ : Lei2 F)) := by
  rw [LeftLeibnizAlgebra.center_toSubmodule_eq_inf, leftCenter_eq, rightCenter_eq, inf_idem]

/-- Over any field `F`, `Lei2 F` has nilpotency class `2`. -/
theorem hasNilpotencyClass_two (F : Type u) [Field F] :
    HasNilpotencyClass F (Lei2 F) 2 := by
  rw [hasNilpotencyClass_iff]
  have h3 : ((2 + 1 : ℕ) : Ordinal.{u}) = (2 : Ordinal.{u}) + 1 := rfl
  have h2 : ((2 : ℕ) : Ordinal.{u}) = 2 := rfl
  have h12 : (1 : Ordinal.{u}) ≤ 2 := by norm_num
  rw [h3, LeftLeibnizAlgebra.lowerCentralSeries_add_one h12, h2,
    LeftLeibnizAlgebra.lowerCentralSeries_two, LeftLeibnizAlgebra.derivedIdeal_toSubmodule,
    derived_eq]
  refine ⟨?_, fun hbot ↦ one_ne_zero (α := F) (congrArg (fun x : Lei2 F ↦ x.c₃)
    ((Submodule.mem_bot F).mp (hbot ▸ Submodule.mem_span_singleton_self (a₃ : Lei2 F))))⟩
  rw [eq_bot_iff, LeftLeibnizAlgebra.bracketSubmodule_le_iff]
  intro x _ y hy
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [Submodule.mem_bot]
  ext <;> simp

/-- Over any field `F`, `nilpotencyClass F (Lei2 F) = 2`. -/
theorem nilpotencyClass_eq (F : Type u) [Field F] :
    nilpotencyClass F (Lei2 F) = 2 :=
  nilpotencyClass_eq_of_hasNilpotencyClass F (Lei2 F) (hasNilpotencyClass_two F)

/-- Two-dimensional cyclic ideal `A = F a₁ ⊔ F a₃` of `Lei2 F`. -/
def idealA (F : Type u) [Field F] : LeftLeibnizIdeal F (Lei2 F) where
  toSubmodule := (F ∙ (a₁ : Lei2 F)) ⊔ (F ∙ (a₃ : Lei2 F))
  lie_mem_left' {x y} _ := by
    change ⁅x, y⁆ ∈ (F ∙ (a₁ : Lei2 F)) ⊔ (F ∙ (a₃ : Lei2 F))
    exact Submodule.mem_sup_right
      (Submodule.mem_span_singleton.mpr ⟨x.c₁ * y.c₁, by ext <;> simp⟩)
  lie_mem_right' {x y} _ := by
    change ⁅x, y⁆ ∈ (F ∙ (a₁ : Lei2 F)) ⊔ (F ∙ (a₃ : Lei2 F))
    exact Submodule.mem_sup_right
      (Submodule.mem_span_singleton.mpr ⟨x.c₁ * y.c₁, by ext <;> simp⟩)

theorem idealA_toSubmodule (F : Type u) [Field F] :
    (idealA F).toSubmodule = (F ∙ (a₁ : Lei2 F)) ⊔ (F ∙ (a₃ : Lei2 F)) := rfl

@[simp, grind =] theorem mem_idealA_iff {F : Type u} [Field F] {z : Lei2 F} :
    z ∈ idealA F ↔ z.c₂ = 0 := by
  change z ∈ (F ∙ (a₁ : Lei2 F)) ⊔ (F ∙ (a₃ : Lei2 F)) ↔ z.c₂ = 0
  refine ⟨fun hz ↦ ?_, fun h2 ↦ ?_⟩
  · obtain ⟨r, v, hv, rfl⟩ := mem_span_singleton_sup_iff.mp hz
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hv
    simp
  · rw [show z = z.c₁ • a₁ + z.c₃ • a₃ by ext <;> simp [h2]]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₁))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₃))

/-- Explicit isomorphism of left Leibniz `F`-algebras between `Lei2.idealA F` and
`CyclicLeibniz F`. -/
def idealAEquivCyclic (F : Type u) [Field F] :
    LeibnizEquiv F (idealA F).toLeftLeibnizSubalgebra (CyclicLeibniz F) where
  toFun x := CyclicLeibniz.mk x.1.c₁ x.1.c₃
  invFun p := ⟨p.1 • a₁ + p.2 • a₃, by simp⟩
  left_inv x := Subtype.ext <| by have hx2 := mem_idealA_iff.mp x.2; ext <;> simp [hx2]
  right_inv _ := Prod.ext (by simp) (by simp)
  map_add' _ _ := Prod.ext rfl rfl
  map_smul' _ _ := Prod.ext rfl rfl
  map_lie' _ _ := Prod.ext rfl rfl

@[simp, grind =] theorem idealAEquivCyclic_apply (F : Type u) [Field F]
    (x : (idealA F).toLeftLeibnizSubalgebra) :
    idealAEquivCyclic F x = CyclicLeibniz.mk x.1.c₁ x.1.c₃ := rfl

/-- One-dimensional central ideal `B = F ∙ a₂` of `Lei2 F`. -/
def idealB (F : Type u) [Field F] : LeftLeibnizIdeal F (Lei2 F) where
  toSubmodule := F ∙ (a₂ : Lei2 F)
  lie_mem_left' {x y} hx := by
    change x ∈ F ∙ (a₂ : Lei2 F) at hx
    change ⁅x, y⁆ ∈ F ∙ (a₂ : Lei2 F)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have h0 : ⁅r • (a₂ : Lei2 F), y⁆ = 0 := by ext <;> simp
    rw [h0]
    exact Submodule.zero_mem _
  lie_mem_right' {x y} hy := by
    change y ∈ F ∙ (a₂ : Lei2 F) at hy
    change ⁅x, y⁆ ∈ F ∙ (a₂ : Lei2 F)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have h0 : ⁅x, r • (a₂ : Lei2 F)⁆ = 0 := by ext <;> simp
    rw [h0]
    exact Submodule.zero_mem _

theorem idealB_toSubmodule (F : Type u) [Field F] :
    (idealB F).toSubmodule = F ∙ (a₂ : Lei2 F) := rfl

/-- `Lei2 F` is the internal direct sum of its ideals `idealA F` and `idealB F`. -/
theorem isCompl_idealA_idealB (F : Type u) [Field F] :
    IsCompl (idealA F).toSubmodule (idealB F).toSubmodule := by
  refine ⟨disjoint_iff_inf_le.mpr fun x ⟨hxA, hxB⟩ ↦ ?_, codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hxB
    rw [Submodule.mem_bot]
    ext <;> simp [mem_idealA_iff.mp hxA]
  · rw [show x = (x.c₁ • a₁ + x.c₃ • a₃) + x.c₂ • a₂ by ext <;> simp]
    exact Submodule.add_mem_sup (by simp)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a₂))

end Lei2

end ConcreteInvariants

end Papers.arxiv_2305_00592
