module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Boqing Xue, "New-type
   Quasirandom Groups and Applications", arXiv:2308.01504, https://arxiv.org/abs/2308.01504,
   DOI: https://doi.org/10.1007/s00041-024-10118-7. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2308_01504.Basic

import PaperLib.GroupTheory.SpecialLinearTwo.RepresentationBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.InvariantForm.Hermitian

/-!
# Gowers Quasirandomness and $D$-Quasirandomness on Semidirect Products

This module formalizes Gowers $D$-quasirandomness and the paper's generalized notion of
$D$-quasirandomness on a normal subgroup for `arXiv:2308.01504`:

1. **Gowers $D$-quasirandomness**:
   `IsQuasirandom G D`, universe-polymorphic degree bounds on arbitrary finite-dimensional complex
   representations, reduction to irreducible representations via positive-definite $G$-invariant
   Hermitian forms, criteria from complete pairwise-inequivalent irreducible families, and
   $(\lvert F \rvert - 1) / 2$-quasirandomness of $\mathrm{SL}(2, F)$ in odd characteristic.
2. **$D$-quasirandomness on $N$**:
   `IsQuasirandomOn φ D`, reduction to irreducible Type II representations and complete families,
   restriction along homomorphisms $H_0 \to H_1$, combination of Type I and Type II bounds into
   Gowers quasirandomness of $N \rtimes_\varphi H$, and equivalence with Gowers
   $D$-quasirandomness when $H = \{1\}$.

## Main declarations

* `Papers.arxiv_2308_01504.IsQuasirandom`, `Papers.arxiv_2308_01504.IsQuasirandom.le_finrank`,
  `Papers.arxiv_2308_01504.isQuasirandom_iff_irreducible`,
  `Papers.arxiv_2308_01504.isQuasirandom_of_complete_family`,
  `Papers.arxiv_2308_01504.isQuasirandom_iff_of_mulEquiv`:
  Gowers `D`-quasirandomness of groups and its irreducible and character-completeness criteria.
* `Papers.arxiv_2308_01504.sl2_isQuasirandom`: Gowers `((|F| - 1) / 2)`-quasirandomness of
  `SL(2, F)` for finite fields `F` with `ringChar F ≠ 2`.
* `Papers.arxiv_2308_01504.IsQuasirandomOn`,
  `Papers.arxiv_2308_01504.IsQuasirandomOn.le_finrank`,
  `Papers.arxiv_2308_01504.isQuasirandomOn_iff_irreducible`,
  `Papers.arxiv_2308_01504.isQuasirandomOn_of_complete_family`,
  `Papers.arxiv_2308_01504.IsQuasirandomOn.of_comp`,
  `Papers.arxiv_2308_01504.isQuasirandom_min`,
  `Papers.arxiv_2308_01504.isQuasirandomOn_punit_iff`:
  `D`-quasirandomness of `N ⋊[φ] H` on `N` and its structural properties.

## Source correspondence

* Section 1 (`main.tex`, lines 187–206): `IsQuasirandom`, `sl2_isQuasirandom`.
* Section 1.1 (`main.tex`, lines 265–270, Definition 1.2): `IsQuasirandomOn`,
  `isQuasirandomOn_punit_iff`.
* Section 1.2 (`main.tex`, lines 394–396, ):
  `IsQuasirandomOn.of_comp`, `isQuasirandom_min`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_01504

open scoped MatrixGroups

/-! ### Private representation-theoretic helpers -/

section Helpers

open scoped ComplexOrder

private def conjRepresentation {k G V W : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    (e : V ≃ₗ[k] W) (ρ : Representation k G V) : Representation k G W where
  toFun g := e.conj (ρ g)
  map_one' := by ext w; simp
  map_mul' g₁ g₂ := by ext w; simp

private def conjRepresentationEquiv {k G V W : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    (e : V ≃ₗ[k] W) (ρ : Representation k G V) :
    ρ.Equiv (conjRepresentation e ρ) :=
  Representation.Equiv.mk e fun g ↦ by ext v; simp [conjRepresentation]

private def sesqOrtho {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (W : Submodule ℂ V) : Submodule ℂ V where
  carrier := {v : V | ∀ w ∈ W, H w v = 0}
  zero_mem' w _ := map_zero (H w)
  add_mem' {x y} hx hy w hw := by rw [map_add, hx w hw, hy w hw, add_zero]
  smul_mem' c {x} hx w hw := by rw [map_smul, hx w hw, smul_zero]

private lemma sup_sesqOrtho_eq_top {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hSymm : H.IsSymm) (hDef : ∀ x : V, x ≠ 0 → H x x ≠ 0) :
    ∀ (n : ℕ) (W : Submodule ℂ V), Module.finrank ℂ W = n → W ⊔ sesqOrtho H W = ⊤ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hWn
    by_cases hW : W = ⊥
    · subst hW
      rw [eq_top_iff]
      intro v _
      refine Submodule.mem_sup_right fun w hw ↦ ?_
      rw [Submodule.mem_bot] at hw
      subst hw
      simp
    · obtain ⟨u₀, hu₀W, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      have hu₀₀ : H u₀ u₀ ≠ 0 := hDef u₀ hu₀_ne
      let W₁ : Submodule ℂ V := W ⊓ LinearMap.ker (H u₀)
      have hW₁_lt : W₁ < W := by
        refine lt_of_le_of_ne inf_le_left fun hEq ↦ hu₀₀ ?_
        have hu₀W₁ : u₀ ∈ W₁ := hEq ▸ hu₀W
        exact hu₀W₁.2
      have hW₁_dim : Module.finrank ℂ W₁ < n :=
        hWn ▸ Submodule.finrank_lt_finrank_of_lt hW₁_lt
      have hW₁_sup : W₁ ⊔ sesqOrtho H W₁ = ⊤ := ih _ hW₁_dim W₁ rfl
      have hu₀_ortho : u₀ ∈ sesqOrtho H W₁ := by
        intro w₁ hw₁
        have h0 : H u₀ w₁ = 0 := hw₁.2
        have hs := hSymm.eq u₀ w₁
        rw [h0, map_zero] at hs
        exact hs.symm
      rw [eq_top_iff]
      intro v _
      have hv_top : v ∈ W₁ ⊔ sesqOrtho H W₁ := hW₁_sup ▸ Submodule.mem_top
      obtain ⟨w₁, hw₁, z, hz, rfl⟩ := Submodule.mem_sup.mp hv_top
      let c : ℂ := H u₀ z / H u₀ u₀
      let z' : V := z - c • u₀
      have hz'_u₀ : H u₀ z' = 0 := by
        simp only [z', c, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu₀₀, sub_self]
      have hz'_W₁ : z' ∈ sesqOrtho H W₁ :=
        (sesqOrtho H W₁).sub_mem hz ((sesqOrtho H W₁).smul_mem c hu₀_ortho)
      have hz'_W : z' ∈ sesqOrtho H W := by
        intro w hw
        let d : ℂ := H u₀ w / H u₀ u₀
        let w' : V := w - d • u₀
        have hw'_W₁ : w' ∈ W₁ := by
          rw [Submodule.mem_inf, LinearMap.mem_ker]
          refine ⟨W.sub_mem hw (W.smul_mem d hu₀W), ?_⟩
          simp only [w', d, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu₀₀, sub_self]
        have hw_eq : w = w' + d • u₀ := by simp [w']
        rw [hw_eq, map_add, LinearMap.add_apply, hz'_W₁ w' hw'_W₁, H.map_smulₛₗ,
          LinearMap.smul_apply, hz'_u₀, smul_zero, add_zero]
      refine Submodule.mem_sup.mpr ⟨w₁ + c • u₀, W.add_mem hw₁.1 (W.smul_mem c hu₀W), z', hz'_W, ?_⟩
      simp [z']

private lemma le_finrank_of_irreducible_on {G : Type*} [Group G] [Finite G] (S : Set G) {D : ℝ}
    (hirr : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ G W) [σ.IsIrreducible],
      (∃ g ∈ S, σ g ≠ 1) → D ≤ (Module.finrank ℂ W : ℝ)) :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V),
      Module.finrank ℂ V = n → (∃ g ∈ S, ρ g ≠ 1) → D ≤ (Module.finrank ℂ V : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ ρ hVn hnt
    by_cases hirrV : ρ.IsIrreducible
    · exact hirr V ρ hnt
    · obtain ⟨g₀, hg₀S, hg₀⟩ := hnt
      have hV_nontriv : Nontrivial V := by
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        exact hg₀ (LinearMap.ext fun v ↦ Subsingleton.elim _ _)
      have hbot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
        intro hEq
        have hsub_eq : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule hEq
        exact bot_ne_top hsub_eq
      have hex_proper : ∃ U : Subrepresentation ρ, U ≠ ⊥ ∧ U ≠ ⊤ := by
        by_contra! hall
        have hsimple : ρ.IsIrreducible :=
          { exists_pair_ne := ⟨⊥, ⊤, hbot_ne_top⟩
            eq_bot_or_eq_top := fun U ↦ by
              by_cases hU : U = ⊥
              · exact Or.inl hU
              · exact Or.inr (hall U hU) }
        exact hirrV hsimple
      obtain ⟨U, hU_bot, hU_top⟩ := hex_proper
      obtain ⟨H, hH_inv, hH_psd, hH_def⟩ :=
        Representation.exists_isInvariantSesqForm_isPosSemidef_apply_self_ne_zero ρ
      let W' : Submodule ℂ V := sesqOrtho H U.toSubmodule
      let U' : Subrepresentation ρ :=
        { toSubmodule := W'
          apply_mem_toSubmodule := fun g v hv u hu ↦ by
            have hu' : ρ g⁻¹ u ∈ U.toSubmodule := U.apply_mem_toSubmodule g⁻¹ hu
            calc H u (ρ g v) = H (ρ g (ρ g⁻¹ u)) (ρ g v) := by simp
              _ = H (ρ g⁻¹ u) v := hH_inv.apply g (ρ g⁻¹ u) v
              _ = 0 := hv (ρ g⁻¹ u) hu' }
      have h_inf : U.toSubmodule ⊓ W' = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        rw [Submodule.mem_bot]
        by_contra hx_ne
        exact hH_def x hx_ne (hx.2 x hx.1)
      have h_sup : U.toSubmodule ⊔ W' = ⊤ :=
        sup_sesqOrtho_eq_top hH_psd.isSymm hH_def _ U.toSubmodule rfl
      have hU_sub_bot : U.toSubmodule ≠ ⊥ := fun h ↦
        hU_bot (Subrepresentation.toSubmodule_injective h)
      have hU_sub_top : U.toSubmodule ≠ ⊤ := fun h ↦
        hU_top (Subrepresentation.toSubmodule_injective h)
      have hW'_bot : W' ≠ ⊥ := by
        intro h
        apply hU_sub_top
        rw [← sup_bot_eq U.toSubmodule, ← h, h_sup]
      have hdim_sum : Module.finrank ℂ U.toSubmodule + Module.finrank ℂ W' = n := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq U.toSubmodule W'
        rw [h_sup, h_inf, finrank_top, finrank_bot, add_zero, hVn] at h
        exact h.symm
      have hU_pos : 0 < Module.finrank ℂ U.toSubmodule := by
        have : Nontrivial U.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hU_sub_bot
        exact Module.finrank_pos
      have hW'_pos : 0 < Module.finrank ℂ W' := by
        have : Nontrivial W' := Submodule.nontrivial_iff_ne_bot.mpr hW'_bot
        exact Module.finrank_pos
      have hnt_or : U.toRepresentation g₀ ≠ 1 ∨ U'.toRepresentation g₀ ≠ 1 := by
        by_contra! hboth
        apply hg₀
        ext v
        have hv : v ∈ U.toSubmodule ⊔ W' := h_sup ▸ Submodule.mem_top
        obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
        have hu_fix : ρ g₀ u = u := by
          have h1 := LinearMap.congr_fun hboth.1 ⟨u, hu⟩
          exact congrArg Subtype.val h1
        have hw_fix : ρ g₀ w = w := by
          have h2 := LinearMap.congr_fun hboth.2 ⟨w, hw⟩
          exact congrArg Subtype.val h2
        simp [map_add, hu_fix, hw_fix]
      rcases hnt_or with hU_nt | hU'_nt
      · have hle : D ≤ (Module.finrank ℂ U.toSubmodule : ℝ) :=
          ih _ (by omega) U.toSubmodule U.toRepresentation rfl ⟨g₀, hg₀S, hU_nt⟩
        have hcast : (Module.finrank ℂ U.toSubmodule : ℝ) ≤ (Module.finrank ℂ V : ℝ) := by
          exact_mod_cast (by omega : Module.finrank ℂ U.toSubmodule ≤ Module.finrank ℂ V)
        exact hle.trans hcast
      · have hW'_lt : Module.finrank ℂ U'.toSubmodule < n := by
          change Module.finrank ℂ W' < n
          omega
        have hle : D ≤ (Module.finrank ℂ U'.toSubmodule : ℝ) :=
          ih _ hW'_lt U'.toSubmodule U'.toRepresentation rfl ⟨g₀, hg₀S, hU'_nt⟩
        have hcast : (Module.finrank ℂ U'.toSubmodule : ℝ) ≤ (Module.finrank ℂ V : ℝ) := by
          change (Module.finrank ℂ W' : ℝ) ≤ (Module.finrank ℂ V : ℝ)
          exact_mod_cast (by omega : Module.finrank ℂ W' ≤ Module.finrank ℂ V)
        exact hle.trans hcast

private lemma le_finrank_of_complete_family_on {G : Type*} [Group G] [Finite G] (S : Set G)
    {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i : ι, Representation ℂ G (W i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {D : ℝ} (hdeg : ∀ i, (∃ g ∈ S, ρ i g ≠ 1) → D ≤ (Module.finrank ℂ (W i) : ℝ))
    (V : Type) [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ G V) [σ.IsIrreducible] (hnt : ∃ g ∈ S, σ g ≠ 1) :
    D ≤ (Module.finrank ℂ V : ℝ) := by
  have hG_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hG_ne
  obtain ⟨i, ⟨e⟩⟩ := TauCeti.ClassFunction.exists_nonempty_equiv ρ hind hcard σ
  obtain ⟨g, hgS, hg⟩ := hnt
  have hgi : ρ i g ≠ 1 := fun h1 ↦ hg ((map_eq_one_iff_of_equiv e g).mpr h1)
  have hfin : Module.finrank ℂ V = Module.finrank ℂ (W i) := e.toLinearEquiv.finrank_eq
  rw [hfin]
  exact hdeg i ⟨g, hgS, hgi⟩

end Helpers

/-! ### 1. Gowers `D`-quasirandomness -/

section GowersQuasirandom

/-- A group `G` is Gowers `D`-quasirandom if `0 < D` and every nontrivial finite-dimensional
complex representation of `G` has dimension at least `D`. -/
def IsQuasirandom (G : Type*) [Group G] (D : ℝ) : Prop :=
  0 < D ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), (∃ g : G, ρ g ≠ 1) → D ≤ (Module.finrank ℂ V : ℝ)

theorem isQuasirandom_def (G : Type*) [Group G] (D : ℝ) :
    IsQuasirandom G D ↔
      0 < D ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), (∃ g : G, ρ g ≠ 1) → D ≤ (Module.finrank ℂ V : ℝ) :=
  Iff.rfl

/-- If `G` is `D`-quasirandom, then `D` is strictly positive. -/
theorem IsQuasirandom.pos {G : Type*} [Group G] {D : ℝ} (h : IsQuasirandom G D) : 0 < D :=
  h.1

/-- Monotonicity of Gowers quasirandomness in the degree threshold `D`. -/
theorem IsQuasirandom.mono {G : Type*} [Group G] {D₁ D₂ : ℝ}
    (h : IsQuasirandom G D₂) (hD₁ : 0 < D₁) (hD : D₁ ≤ D₂) :
    IsQuasirandom G D₁ :=
  ⟨hD₁, fun V _ _ _ ρ hnt ↦ hD.trans (h.2 V ρ hnt)⟩

/-- Universe-polymorphic elimination for `IsQuasirandom`: every nontrivial finite-dimensional
complex representation of `G` in any universe has dimension at least `D`. -/
theorem IsQuasirandom.le_finrank {G : Type*} [Group G] {D : ℝ} (hG : IsQuasirandom G D)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hnt : ∃ g : G, ρ g ≠ 1) :
    D ≤ (Module.finrank ℂ V : ℝ) := by
  let n := Module.finrank ℂ V
  let e : V ≃ₗ[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ V).equivFun
  let ρ' : Representation ℂ G (Fin n → ℂ) := conjRepresentation e ρ
  obtain ⟨g, hg⟩ := hnt
  have hg' : ρ' g ≠ 1 := fun h1 ↦
    hg ((map_eq_one_iff_of_equiv (conjRepresentationEquiv e ρ) g).mpr h1)
  have hle := hG.2 (Fin n → ℂ) ρ' ⟨g, hg'⟩
  simpa [n] using hle

private lemma isQuasirandom_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {D : ℝ} (hG₁ : IsQuasirandom G₁ D) :
    IsQuasirandom G₂ D := by
  refine ⟨hG₁.pos, fun V _ _ _ ρ ⟨b, hb⟩ ↦ ?_⟩
  refine hG₁.le_finrank (ρ.comp e.toMonoidHom) ⟨e.symm b, ?_⟩
  simpa using hb

/-- Gowers `D`-quasirandomness is preserved under group isomorphisms. -/
theorem isQuasirandom_iff_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (D : ℝ) :
    IsQuasirandom G₁ D ↔ IsQuasirandom G₂ D :=
  ⟨isQuasirandom_of_mulEquiv e, isQuasirandom_of_mulEquiv e.symm⟩

/-- For a finite group `G`, Gowers `D`-quasirandomness is equivalent to requiring `0 < D` and that
every nontrivial irreducible complex representation of `G` has dimension at least `D`. -/
theorem isQuasirandom_iff_irreducible {G : Type*} [Group G] [Finite G] {D : ℝ} :
    IsQuasirandom G D ↔
      0 < D ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V) [ρ.IsIrreducible],
        (∃ g : G, ρ g ≠ 1) → D ≤ (Module.finrank ℂ V : ℝ) := by
  refine ⟨fun h ↦ ⟨h.1, fun V _ _ _ ρ _ hnt ↦ h.2 V ρ hnt⟩, fun ⟨hD, hirr⟩ ↦ ⟨hD, ?_⟩⟩
  intro V _ _ _ ρ ⟨g, hg⟩
  refine le_finrank_of_irreducible_on (Set.univ : Set G) ?_ (Module.finrank ℂ V) V ρ rfl
    ⟨g, Set.mem_univ g, hg⟩
  intro W _ _ _ σ _ ⟨x, _, hx⟩
  exact hirr W σ ⟨x, hx⟩

/-- Complete-family criterion for Gowers `D`-quasirandomness of a finite group `G`: if `ρ` is a
pairwise-inequivalent family of irreducible complex representations of size
`Nat.card (ConjClasses G)` whose nontrivial members all have dimension at least `D > 0`, then `G`
is `D`-quasirandom. -/
theorem isQuasirandom_of_complete_family {G : Type*} [Group G] [Finite G]
    {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i : ι, Representation ℂ G (W i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    {D : ℝ} (hD : 0 < D)
    (hdeg : ∀ i, (∃ g : G, ρ i g ≠ 1) → D ≤ (Module.finrank ℂ (W i) : ℝ)) :
    IsQuasirandom G D := by
  refine isQuasirandom_iff_irreducible.mpr ⟨hD, fun V _ _ _ σ _ ⟨g, hg⟩ ↦ ?_⟩
  refine le_finrank_of_complete_family_on (Set.univ : Set G) ρ hind hcard ?_ V σ
    ⟨g, Set.mem_univ g, hg⟩
  intro i ⟨x, _, hx⟩
  exact hdeg i ⟨x, hx⟩

/-- For a finite field `F` of odd characteristic (`ringChar F ≠ 2`), the special linear group
`SL(2, F)` is `((Fintype.card F - 1) / 2)`-quasirandom. -/
theorem sl2_isQuasirandom {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    IsQuasirandom SL(2, F) (((Fintype.card F : ℝ) - 1) / 2) := by
  have : NeZero (2 : F) := ⟨Ring.two_ne_zero hF⟩
  have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  have hcard_ge : 3 ≤ Fintype.card F := by omega
  have hdiv_eq : 2 * ((Fintype.card F - 1) / 2) + 1 = Fintype.card F := by omega
  have hdiv_real : 2 * (((Fintype.card F - 1) / 2 : ℕ) : ℝ) + 1 = (Fintype.card F : ℝ) := by
    exact_mod_cast hdiv_eq
  have hcard_real : (3 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hcard_ge
  refine ⟨by linarith, fun V _ _ _ ρ hnt ↦ ?_⟩
  have hnat : (Fintype.card F - 1) / 2 ≤ Module.finrank ℂ V :=
    Matrix.SpecialLinearGroup.finrank_ge_of_nontrivial_representation ρ hnt
  have hreal : (((Fintype.card F - 1) / 2 : ℕ) : ℝ) ≤ (Module.finrank ℂ V : ℝ) := by
    exact_mod_cast hnat
  linarith

end GowersQuasirandom

/-! ### 2. `D`-quasirandomness on `N` for `N ⋊[φ] H` -/

section SemidirectQuasirandom

/-- A semidirect product `N ⋊[φ] H` is `D`-quasirandom on `N` if `0 < D` and every
finite-dimensional complex representation of `N ⋊[φ] H` of Type II has dimension at least `D`. -/
def IsQuasirandomOn {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) (D : ℝ) : Prop :=
  0 < D ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (N ⋊[φ] H) V),
    IsTypeII ρ → D ≤ (Module.finrank ℂ V : ℝ)

theorem isQuasirandomOn_def {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N) (D : ℝ) :
    IsQuasirandomOn φ D ↔
      0 < D ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ (N ⋊[φ] H) V),
        IsTypeII ρ → D ≤ (Module.finrank ℂ V : ℝ) :=
  Iff.rfl

/-- If `N ⋊[φ] H` is `D`-quasirandom on `N`, then `D` is strictly positive. -/
theorem IsQuasirandomOn.pos {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N} {D : ℝ}
    (h : IsQuasirandomOn φ D) : 0 < D :=
  h.1

/-- Monotonicity of `IsQuasirandomOn` in the degree threshold `D`. -/
theorem IsQuasirandomOn.mono {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N}
    {D₁ D₂ : ℝ} (h : IsQuasirandomOn φ D₂) (hD₁ : 0 < D₁) (hD : D₁ ≤ D₂) :
    IsQuasirandomOn φ D₁ :=
  ⟨hD₁, fun V _ _ _ ρ hII ↦ hD.trans (h.2 V ρ hII)⟩

/-- Universe-polymorphic elimination for `IsQuasirandomOn`: every finite-dimensional complex
representation of `N ⋊[φ] H` of Type II in any universe has dimension at least `D`. -/
theorem IsQuasirandomOn.le_finrank {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N}
    {D : ℝ} (hG : IsQuasirandomOn φ D)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (N ⋊[φ] H) V)
    (hII : IsTypeII ρ) :
    D ≤ (Module.finrank ℂ V : ℝ) := by
  let n := Module.finrank ℂ V
  let e : V ≃ₗ[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ V).equivFun
  let ρ' : Representation ℂ (N ⋊[φ] H) (Fin n → ℂ) := conjRepresentation e ρ
  have hII' : IsTypeII ρ' :=
    (isTypeII_iff_of_equiv (conjRepresentationEquiv e ρ)).mp hII
  have hle := hG.2 (Fin n → ℂ) ρ' hII'
  simpa [n] using hle

/-- For finite groups `N` and `H`, `D`-quasirandomness of `N ⋊[φ] H` on `N` is equivalent to
requiring `0 < D` and that every irreducible Type II complex representation of `N ⋊[φ] H` has
dimension at least `D`. -/
theorem isQuasirandomOn_iff_irreducible {N H : Type*} [Group N] [Group H]
    [Finite N] [Finite H] {φ : H →* MulAut N} {D : ℝ} :
    IsQuasirandomOn φ D ↔
      0 < D ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ (N ⋊[φ] H) V) [ρ.IsIrreducible],
        IsTypeII ρ → D ≤ (Module.finrank ℂ V : ℝ) := by
  let _ := instFiniteSemidirectProduct φ
  refine ⟨fun h ↦ ⟨h.1, fun V _ _ _ ρ _ hII ↦ h.2 V ρ hII⟩, fun ⟨hD, hirr⟩ ↦ ⟨hD, ?_⟩⟩
  intro V _ _ _ ρ hII
  rw [isTypeII_def] at hII
  obtain ⟨z, hz⟩ := hII
  refine le_finrank_of_irreducible_on (Set.range (SemidirectProduct.inl : N →* N ⋊[φ] H))
    ?_ (Module.finrank ℂ V) V ρ rfl ⟨SemidirectProduct.inl z, ⟨z, rfl⟩, hz⟩
  rintro W _ _ _ σ _ ⟨_, ⟨x, rfl⟩, hx⟩
  exact hirr W σ ((isTypeII_def _).mpr ⟨x, hx⟩)

/-- Complete-family criterion for `D`-quasirandomness of a finite semidirect product `N ⋊[φ] H` on
`N`: if `ρ` is a pairwise-inequivalent family of irreducible complex representations of size
`Nat.card (ConjClasses (N ⋊[φ] H))` whose Type II members all have dimension at least `D > 0`, then
`N ⋊[φ] H` is `D`-quasirandom on `N`. -/
theorem isQuasirandomOn_of_complete_family {N H : Type*} [Group N] [Group H]
    [Finite N] [Finite H] {φ : H →* MulAut N}
    {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i : ι, Representation ℂ (N ⋊[φ] H) (W i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses (N ⋊[φ] H)))
    {D : ℝ} (hD : 0 < D)
    (hdeg : ∀ i, IsTypeII (ρ i) → D ≤ (Module.finrank ℂ (W i) : ℝ)) :
    IsQuasirandomOn φ D := by
  let _ := instFiniteSemidirectProduct φ
  refine isQuasirandomOn_iff_irreducible.mpr ⟨hD, fun V _ _ _ σ _ hII ↦ ?_⟩
  rw [isTypeII_def] at hII
  obtain ⟨z, hz⟩ := hII
  refine le_finrank_of_complete_family_on (Set.range (SemidirectProduct.inl : N →* N ⋊[φ] H))
    ρ hind hcard ?_ V σ ⟨SemidirectProduct.inl z, ⟨z, rfl⟩, hz⟩
  rintro i ⟨_, ⟨x, rfl⟩, hx⟩
  exact hdeg i ((isTypeII_def _).mpr ⟨x, hx⟩)

/-- If `N ⋊[φ.comp ι] H₀` is `D`-quasirandom on `N` along a group homomorphism `ι : H₀ →* H₁`,
then `N ⋊[φ] H₁` is also `D`-quasirandom on `N`. -/
theorem IsQuasirandomOn.of_comp {N H₀ H₁ : Type*} [Group N] [Group H₀] [Group H₁]
    {φ : H₁ →* MulAut N} (ι : H₀ →* H₁) {D : ℝ} (h : IsQuasirandomOn (φ.comp ι) D) :
    IsQuasirandomOn φ D := by
  refine ⟨h.pos, fun V _ _ _ ρ hII ↦ ?_⟩
  rw [isTypeII_def] at hII
  obtain ⟨z, hz⟩ := hII
  let f : N ⋊[φ.comp ι] H₀ →* N ⋊[φ] H₁ :=
    SemidirectProduct.map (MonoidHom.id N) ι fun _ ↦ rfl
  refine h.le_finrank (ρ.comp f) ((isTypeII_def _).mpr ⟨z, ?_⟩)
  simpa [f] using hz

/-- If `H` is Gowers `D₁`-quasirandom and `N ⋊[φ] H` is `D₂`-quasirandom on `N`, then `N ⋊[φ] H`
is Gowers `(min D₁ D₂)`-quasirandom. -/
theorem isQuasirandom_min {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N}
    {D₁ D₂ : ℝ} (hH : IsQuasirandom H D₁) (hN : IsQuasirandomOn φ D₂) :
    IsQuasirandom (N ⋊[φ] H) (min D₁ D₂) := by
  refine ⟨lt_min hH.pos hN.pos, fun V _ _ _ ρ hnt ↦ ?_⟩
  rcases isTypeI_or_isTypeII ρ with hI | hII
  · rw [isTypeI_def] at hI
    obtain ⟨ρH, rfl⟩ := hI
    obtain ⟨g, hg⟩ := hnt
    exact min_le_of_left_le (hH.le_finrank ρH ⟨SemidirectProduct.rightHom g, hg⟩)
  · exact min_le_of_right_le (hN.le_finrank ρ hII)

/-- Viewing a group `G` as the semidirect product `G ⋊[1] PUnit`, `D`-quasirandomness on `G`
coincides with Gowers `D`-quasirandomness of `G`. -/
@[simp, grind =]
theorem isQuasirandomOn_punit_iff (G : Type*) [Group G] (D : ℝ) :
    IsQuasirandomOn (1 : PUnit →* MulAut G) D ↔ IsQuasirandom G D := by
  rw [← (isQuasirandom_iff_of_mulEquiv (mulEquivPUnit G) D), isQuasirandomOn_def,
    isQuasirandom_def]
  refine and_congr_right fun _ ↦ forall_congr' fun V ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun ρ ↦ ?_
  have hiff : IsTypeII ρ ↔ ∃ g : G ⋊[(1 : PUnit →* MulAut G)] PUnit, ρ g ≠ 1 := by
    rw [isTypeII_def]
    refine ⟨fun ⟨z, hz⟩ ↦ ⟨SemidirectProduct.inl z, hz⟩, fun ⟨g, hg⟩ ↦ ⟨g.left, ?_⟩⟩
    have hEq : (SemidirectProduct.inl g.left : G ⋊[(1 : PUnit →* MulAut G)] PUnit) = g := by
      ext; rfl
    rwa [hEq]
  rw [hiff]

end SemidirectQuasirandom

end Papers.arxiv_2308_01504
