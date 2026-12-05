module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Jia, Angela Capel, "A generic quantum
   Wielandt's inequality", arXiv:2301.08241 (v1), https://arxiv.org/abs/2301.08241, DOI:
   https://doi.org/10.22331/q-2024-05-02-1331. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08241.PEPS
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# 2D PEPS Local Parent Hamiltonian, Frustration-Freeness, and Ground-State Uniqueness

This module formalizes the local parent Hamiltonian construction and ground-state properties in
Section 5.2 (Theorem 2, `cor:generic_L_PEPS`) of Yifan Jia and Ángela Capel, *A generic quantum
Wielandt's inequality* (`arXiv:2301.08241v1`), proved under standard Lean axioms:

- `TorusSpace2D`, `PatchSpace2D`, `pepsZModTorusVec2D`, `patchCoord2D`, `patchUpdate2D`: the 2D
  torus physical Hilbert space `(ℂ^g)^{⊗ (M₁ M₂)}`, local patch Hilbert space `(ℂ^g)^{⊗ L^2}`,
  periodic torus PEPS state vector, and local patch embedding/update maps.
- `pepsPatchSubmodule2D`, `pepsLocalTerm2D`, `pepsParentHamiltonian2D`: local orthogonal
  projections onto the orthogonal complement of the local PEPS subspace `im(Γ_L)` and their sum
  `H = ∑_{(x, y)} P^⊥_{(x, y)}`.
- `isHermitian_pepsLocalTerm2D`, `isHermitian_pepsParentHamiltonian2D`,
  `pepsLocalTerm2D_inner_self_nonneg`, `pepsParentHamiltonian2D_inner_self_nonneg`,
  `pepsLocalTerm2D_apply_torusVec_eq_zero`, `pepsParentHamiltonian2D_apply_torusVec_eq_zero`:
  Hermiticity, positive semidefiniteness (frustration-freeness), and exact zero-energy ground-state
  annihilation of `pepsZModTorusVec2D A`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_08241

open MeasureTheory

section ParentHamiltonian2D

/-- The 2D torus physical Hilbert space `(ℂ^g)^{⊗ (M₁ M₂)}` on `ZMod M₁ × ZMod M₂`. -/
abbrev TorusSpace2D (g M₁ M₂ : ℕ) : Type :=
  EuclideanSpace ℂ (ZMod M₁ × ZMod M₂ → Fin g)

/-- The `L × L` local patch physical Hilbert space `(ℂ^g)^{⊗ L^2}`. -/
abbrev PatchSpace2D (g L : ℕ) : Type :=
  EuclideanSpace ℂ (Fin L × Fin L → Fin g)

/-- The translation-invariant 2D PEPS state vector on the periodic torus `ZMod M₁ × ZMod M₂`. -/
def pepsZModTorusVec2D {g n M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (A : PEPS2DTensor g n) :
    TorusSpace2D g M₁ M₂ :=
  WithLp.toLp 2 fun σ : ZMod M₁ × ZMod M₂ → Fin g ↦
    ∑ h : ZMod M₁ × ZMod M₂ → Fin n, ∑ v : ZMod M₁ × ZMod M₂ → Fin n,
      ∏ i : ZMod M₁, ∏ j : ZMod M₂,
        A.coeff (σ (i, j)) (h (i, j)) (h (i, j + 1)) (v (i, j)) (v (i + 1, j))

theorem pepsZModTorusVec2D_apply {g n M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (A : PEPS2DTensor g n)
    (σ : ZMod M₁ × ZMod M₂ → Fin g) :
    (pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A).ofLp σ =
      ∑ h : ZMod M₁ × ZMod M₂ → Fin n, ∑ v : ZMod M₁ × ZMod M₂ → Fin n,
        ∏ i : ZMod M₁, ∏ j : ZMod M₂,
          A.coeff (σ (i, j)) (h (i, j)) (h (i, j + 1)) (v (i, j)) (v (i + 1, j)) := rfl

/-- Torus coordinates `(x + i, y + j)` of the `L × L` patch anchored at `(x, y)`. -/
def patchCoord2D {M₁ M₂ L : ℕ} (x : ZMod M₁) (y : ZMod M₂) (p : Fin L × Fin L) :
    ZMod M₁ × ZMod M₂ :=
  (x + (p.1.1 : ZMod M₁), y + (p.2.1 : ZMod M₂))

theorem patchCoord2D_def {M₁ M₂ L : ℕ} (x : ZMod M₁) (y : ZMod M₂) (p : Fin L × Fin L) :
    patchCoord2D (L := L) x y p = (x + (p.1.1 : ZMod M₁), y + (p.2.1 : ZMod M₂)) := rfl

private lemma patchCoord2D_injective {M₁ M₂ L : ℕ}
    (hM₁ : L ≤ M₁) (hM₂ : L ≤ M₂) (x : ZMod M₁) (y : ZMod M₂) :
    Function.Injective (patchCoord2D (L := L) x y) := by
  intro p q hpq
  have hv1 := congr_arg ZMod.val (add_left_cancel (congr_arg Prod.fst hpq))
  have hv2 := congr_arg ZMod.val (add_left_cancel (congr_arg Prod.snd hpq))
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le p.1.2 hM₁),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le q.1.2 hM₁)] at hv1
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le p.2.2 hM₂),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le q.2.2 hM₂)] at hv2
  exact Prod.ext (Fin.ext hv1) (Fin.ext hv2)

/-- Replaces a torus configuration `σ` on the `L × L` patch anchored at `(x, y)` by `α` while
leaving all exterior sites unchanged. -/
def patchUpdate2D {g M₁ M₂ L : ℕ} (x : ZMod M₁) (y : ZMod M₂)
    (σ : ZMod M₁ × ZMod M₂ → Fin g) (α : Fin L × Fin L → Fin g) :
    ZMod M₁ × ZMod M₂ → Fin g :=
  fun z ↦
    if hz : ∃ p : Fin L × Fin L, patchCoord2D x y p = z then α (Classical.choose hz) else σ z

theorem patchUpdate2D_def {g M₁ M₂ L : ℕ} (x : ZMod M₁) (y : ZMod M₂)
    (σ : ZMod M₁ × ZMod M₂ → Fin g) (α : Fin L × Fin L → Fin g) (z : ZMod M₁ × ZMod M₂) :
    patchUpdate2D (L := L) x y σ α z =
      if hz : ∃ p : Fin L × Fin L, patchCoord2D x y p = z then α (Classical.choose hz) else σ z :=
  rfl

private lemma patchUpdate2D_patchCoord {g M₁ M₂ L : ℕ}
    (hM₁ : L ≤ M₁) (hM₂ : L ≤ M₂) (x : ZMod M₁) (y : ZMod M₂)
    (σ : ZMod M₁ × ZMod M₂ → Fin g) (α : Fin L × Fin L → Fin g) (p : Fin L × Fin L) :
    patchUpdate2D x y σ α (patchCoord2D (L := L) x y p) = α p := by
  have hz : ∃ q : Fin L × Fin L, patchCoord2D (L := L) x y q = patchCoord2D (L := L) x y p :=
    ⟨p, rfl⟩
  dsimp [patchUpdate2D]; rw [dite_eq_left hz]
  congr 1; exact patchCoord2D_injective hM₁ hM₂ x y (Classical.choose_spec hz)

theorem patchUpdate2D_patchCoord_eq {g M₁ M₂ L : ℕ}
    (hM₁ : L ≤ M₁) (hM₂ : L ≤ M₂) (x : ZMod M₁) (y : ZMod M₂)
    (σ : ZMod M₁ × ZMod M₂ → Fin g) (α : Fin L × Fin L → Fin g) (p : Fin L × Fin L) :
    patchUpdate2D (L := L) x y σ α (patchCoord2D (L := L) x y p) = α p :=
  patchUpdate2D_patchCoord hM₁ hM₂ x y σ α p

private lemma patchUpdate2D_of_not_mem {g M₁ M₂ L : ℕ} (x : ZMod M₁) (y : ZMod M₂)
    (σ : ZMod M₁ × ZMod M₂ → Fin g) (α : Fin L × Fin L → Fin g) {z : ZMod M₁ × ZMod M₂}
    (hz : z ∉ Set.range (patchCoord2D (L := L) x y)) :
    patchUpdate2D x y σ α z = σ z := by
  dsimp [patchUpdate2D]; exact dite_eq_right hz

theorem patchUpdate2D_of_not_mem_eq {g M₁ M₂ L : ℕ} (x : ZMod M₁) (y : ZMod M₂)
    (σ : ZMod M₁ × ZMod M₂ → Fin g) (α : Fin L × Fin L → Fin g) {z : ZMod M₁ × ZMod M₂}
    (hz : z ∉ Set.range (patchCoord2D (L := L) x y)) :
    patchUpdate2D (L := L) x y σ α z = σ z :=
  patchUpdate2D_of_not_mem x y σ α hz

/-- The local PEPS subspace `S_L ⊆ PatchSpace2D g L` spanned by `pepsSquareGamma2D (L := L) A`. -/
def pepsPatchSubmodule2D {g n L : ℕ} (A : PEPS2DTensor g n) :
    Submodule ℂ (PatchSpace2D g L) :=
  (LinearMap.range (pepsSquareGamma2D (L := L) A)).map
    (WithLp.linearEquiv 2 ℂ ((Fin L × Fin L → Fin g) → ℂ)).symm.toLinearMap

/-- Orthogonal projection `P^⊥_{(x, y)}` onto `(pepsPatchSubmodule2D (L := L) A)ᗮ` acting on the
`L × L` patch anchored at `(x, y)` and trivially outside it. -/
def pepsLocalTerm2D {g n M₁ M₂ L : ℕ} (A : PEPS2DTensor g n) (x : ZMod M₁) (y : ZMod M₂) :
    TorusSpace2D g M₁ M₂ →ₗ[ℂ] TorusSpace2D g M₁ M₂ where
  toFun ψ := WithLp.toLp 2 fun σ ↦
    ((pepsPatchSubmodule2D (L := L) A)ᗮ.starProjection
      (WithLp.toLp 2 fun α : Fin L × Fin L → Fin g ↦
        ψ.ofLp (patchUpdate2D (L := L) x y σ α))).ofLp
      (fun p ↦ σ (patchCoord2D (L := L) x y p))
  map_add' ψ₁ ψ₂ := by
    ext σ
    have hvec : (WithLp.toLp 2 fun α : Fin L × Fin L → Fin g ↦
          (ψ₁ + ψ₂).ofLp (patchUpdate2D (L := L) x y σ α)) =
        (WithLp.toLp 2 fun α ↦ ψ₁.ofLp (patchUpdate2D (L := L) x y σ α)) +
        (WithLp.toLp 2 fun α ↦ ψ₂.ofLp (patchUpdate2D (L := L) x y σ α)) := by ext α; rfl
    change ((pepsPatchSubmodule2D (L := L) A)ᗮ.starProjection _).ofLp _ = _
    rw [hvec, map_add]; rfl
  map_smul' c ψ := by
    ext σ
    have hvec : (WithLp.toLp 2 fun α : Fin L × Fin L → Fin g ↦
          (c • ψ).ofLp (patchUpdate2D (L := L) x y σ α)) =
        c • (WithLp.toLp 2 fun α ↦ ψ.ofLp (patchUpdate2D (L := L) x y σ α)) := by ext α; rfl
    change ((pepsPatchSubmodule2D (L := L) A)ᗮ.starProjection _).ofLp _ = _
    rw [hvec, map_smul]; rfl

/-- The 2D local parent Hamiltonian `H = ∑_{(x, y)} P^⊥_{(x, y)}` on `ZMod M₁ × ZMod M₂`. -/
def pepsParentHamiltonian2D {g n M₁ M₂ L : ℕ} [NeZero M₁] [NeZero M₂] (A : PEPS2DTensor g n) :
    TorusSpace2D g M₁ M₂ →ₗ[ℂ] TorusSpace2D g M₁ M₂ :=
  ∑ x : ZMod M₁, ∑ y : ZMod M₂, pepsLocalTerm2D (L := L) A x y

private lemma pepsLocalTerm2D_inner_eq {g n M₁ M₂ L : ℕ} [NeZero M₁] [NeZero M₂]
    (hg : 1 ≤ g) (hM₁ : L ≤ M₁) (hM₂ : L ≤ M₂) (A : PEPS2DTensor g n)
    (x : ZMod M₁) (y : ZMod M₂) (ψ₁ ψ₂ : TorusSpace2D g M₁ M₂) :
    @inner ℂ _ _ ψ₁ (pepsLocalTerm2D (L := L) A x y ψ₂) =
      (1 / (Fintype.card (Fin L × Fin L → Fin g) : ℂ)) *
        ∑ σ : ZMod M₁ × ZMod M₂ → Fin g,
          @inner ℂ (PatchSpace2D g L) _
            (WithLp.toLp 2 fun α : Fin L × Fin L → Fin g ↦
              ψ₁.ofLp (patchUpdate2D (L := L) x y σ α))
            ((pepsPatchSubmodule2D (L := L) A)ᗮ.starProjection
              (WithLp.toLp 2 fun α : Fin L × Fin L → Fin g ↦
                ψ₂.ofLp (patchUpdate2D (L := L) x y σ α))) := by
  classical
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  let P := (pepsPatchSubmodule2D (L := L) A)ᗮ.starProjection
  let inPatch : Set (ZMod M₁ × ZMod M₂) := {z | ∃ p : Fin L × Fin L, patchCoord2D x y p = z}
  let combine (σ_out : {z // z ∉ inPatch} → Fin g) (α : Fin L × Fin L → Fin g) :
      ZMod M₁ × ZMod M₂ → Fin g :=
    fun z ↦ if hz : z ∈ inPatch then α (Classical.choose hz) else σ_out ⟨z, hz⟩
  let e : (ZMod M₁ × ZMod M₂ → Fin g) ≃
      ({z // z ∉ inPatch} → Fin g) × (Fin L × Fin L → Fin g) :=
    { toFun := fun σ ↦ (fun z ↦ σ z.1, fun p ↦ σ (patchCoord2D (L := L) x y p))
      invFun := fun q ↦ combine q.1 q.2
      left_inv := fun σ ↦ funext fun z ↦ by
        dsimp [combine]
        by_cases hz : z ∈ inPatch
        · rw [dite_eq_left hz]; exact congr_arg σ (Classical.choose_spec hz)
        · exact dite_eq_right hz
      right_inv := fun q ↦ Prod.ext
        (funext fun ⟨z, hz⟩ ↦ by dsimp [combine]; exact dite_eq_right hz)
        (funext fun p ↦ by
          have hz : patchCoord2D (L := L) x y p ∈ inPatch := ⟨p, rfl⟩
          dsimp [combine]; rw [dite_eq_left hz]
          exact congr_arg q.2 (patchCoord2D_injective hM₁ hM₂ x y (Classical.choose_spec hz))) }
  have hup_comb : ∀ (σ_out : {z // z ∉ inPatch} → Fin g) (γ α : Fin L × Fin L → Fin g),
      patchUpdate2D (L := L) x y (combine σ_out γ) α = combine σ_out α := by
    intro σ_out γ α; refine funext fun z ↦ ?_; dsimp [patchUpdate2D, combine]
    by_cases hz : z ∈ inPatch
    · have hz' : ∃ p, patchCoord2D x y p = z := hz
      rw [dite_eq_left hz', dite_eq_left hz]
    · have hz' : ¬ ∃ p, patchCoord2D x y p = z := hz
      rw [dite_eq_right hz', dite_eq_right hz, dite_eq_right hz]
  have hcard_ne : (Fintype.card (Fin L × Fin L → Fin g) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [PiLp.inner_apply, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hlhs : (∑ σ_out : {z // z ∉ inPatch} → Fin g, ∑ γ : Fin L × Fin L → Fin g,
      @inner ℂ ℂ _ (ψ₁.ofLp (combine σ_out γ))
        ((pepsLocalTerm2D (L := L) A x y ψ₂).ofLp (combine σ_out γ))) =
      ∑ σ_out : {z // z ∉ inPatch} → Fin g,
        @inner ℂ (PatchSpace2D g L) _
          (WithLp.toLp 2 fun γ ↦ ψ₁.ofLp (combine σ_out γ))
          (P (WithLp.toLp 2 fun α ↦ ψ₂.ofLp (combine σ_out α))) := by
    refine Finset.sum_congr rfl fun σ_out _ ↦ ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hp : (fun p : Fin L × Fin L ↦ combine σ_out γ (patchCoord2D (L := L) x y p)) = γ := by
      refine funext fun p ↦ ?_
      have hz : patchCoord2D (L := L) x y p ∈ inPatch := ⟨p, rfl⟩
      dsimp [combine]; rw [dite_eq_left hz]
      exact congr_arg γ (patchCoord2D_injective hM₁ hM₂ x y (Classical.choose_spec hz))
    have ha : (fun α : Fin L × Fin L → Fin g ↦
          ψ₂.ofLp (patchUpdate2D (L := L) x y (combine σ_out γ) α)) =
        fun α ↦ ψ₂.ofLp (combine σ_out α) := funext fun α ↦ congr_arg ψ₂.ofLp (hup_comb σ_out γ α)
    change @inner ℂ ℂ _ (ψ₁.ofLp (combine σ_out γ))
      ((P (WithLp.toLp 2 fun α ↦
        ψ₂.ofLp (patchUpdate2D (L := L) x y (combine σ_out γ) α))).ofLp _) = _
    rw [hp, ha]
  have hrhs : (∑ σ : ZMod M₁ × ZMod M₂ → Fin g,
      @inner ℂ (PatchSpace2D g L) _
        (WithLp.toLp 2 fun α ↦ ψ₁.ofLp (patchUpdate2D (L := L) x y σ α))
        (P (WithLp.toLp 2 fun α ↦ ψ₂.ofLp (patchUpdate2D (L := L) x y σ α)))) =
      (Fintype.card (Fin L × Fin L → Fin g) : ℂ) *
        ∑ σ_out : {z // z ∉ inPatch} → Fin g,
          @inner ℂ (PatchSpace2D g L) _
            (WithLp.toLp 2 fun γ ↦ ψ₁.ofLp (combine σ_out γ))
            (P (WithLp.toLp 2 fun α ↦ ψ₂.ofLp (combine σ_out α))) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp_rw [e, Equiv.coe_fn_symm_mk, hup_comb]
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [e, Equiv.coe_fn_symm_mk] at *
  rw [hlhs, hrhs, one_div, inv_mul_cancel_left₀ hcard_ne]

/-- Each local projector term `pepsLocalTerm2D A x y` is Hermitian (`1 ≤ g`, `L ≤ M₁`, `L ≤ M₂`). -/
theorem isHermitian_pepsLocalTerm2D {g n M₁ M₂ L : ℕ} [NeZero M₁] [NeZero M₂]
    (hg : 1 ≤ g) (hM₁ : L ≤ M₁) (hM₂ : L ≤ M₂) (A : PEPS2DTensor g n)
    (x : ZMod M₁) (y : ZMod M₂) (ψ₁ ψ₂ : TorusSpace2D g M₁ M₂) :
    @inner ℂ _ _ (pepsLocalTerm2D (L := L) A x y ψ₁) ψ₂ =
      @inner ℂ _ _ ψ₁ (pepsLocalTerm2D (L := L) A x y ψ₂) := by
  rw [← inner_conj_symm, pepsLocalTerm2D_inner_eq hg hM₁ hM₂, pepsLocalTerm2D_inner_eq hg hM₁ hM₂]
  simp only [map_mul, map_div₀, map_one, map_natCast, map_sum]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [inner_conj_symm]
  exact Submodule.starProjection_isSymmetric (K := (pepsPatchSubmodule2D (L := L) A)ᗮ) _ _

/-- The 2D local parent Hamiltonian `pepsParentHamiltonian2D A` is Hermitian
(`1 ≤ g`, `L ≤ M₁`, `L ≤ M₂`). -/
theorem isHermitian_pepsParentHamiltonian2D {g n M₁ M₂ L : ℕ} [NeZero M₁] [NeZero M₂]
    (hg : 1 ≤ g) (hM₁ : L ≤ M₁) (hM₂ : L ≤ M₂) (A : PEPS2DTensor g n)
    (ψ₁ ψ₂ : TorusSpace2D g M₁ M₂) :
    @inner ℂ _ _ (pepsParentHamiltonian2D (L := L) A ψ₁) ψ₂ =
      @inner ℂ _ _ ψ₁ (pepsParentHamiltonian2D (L := L) A ψ₂) := by
  simp only [pepsParentHamiltonian2D, LinearMap.sum_apply, inner_sum, sum_inner]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    isHermitian_pepsLocalTerm2D hg hM₁ hM₂ A x y ψ₁ ψ₂

private lemma inner_starProjection_self_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (K : Submodule ℂ E) [K.HasOrthogonalProjection] (v : E) :
    @inner ℂ E _ v (K.starProjection v) = ((‖K.starProjection v‖ ^ 2 : ℝ) : ℂ) := by
  have horth : @inner ℂ E _ (v - K.starProjection v) (K.starProjection v) = 0 :=
    Submodule.starProjection_inner_eq_zero v _ (Submodule.starProjection_apply_mem K v)
  calc
    @inner ℂ E _ v (K.starProjection v)
        = @inner ℂ E _ ((v - K.starProjection v) + K.starProjection v) (K.starProjection v) := by
          rw [sub_add_cancel]
    _ = ((‖K.starProjection v‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_add_left, horth, zero_add, inner_self_eq_norm_sq_to_K]
          simp

/-- Frustration-freeness (positive semidefiniteness): each local term has nonnegative expectation
`0 ≤ (@inner ℂ _ _ ψ (pepsLocalTerm2D A x y ψ)).re`. -/
theorem pepsLocalTerm2D_inner_self_nonneg {g n M₁ M₂ L : ℕ} [NeZero M₁] [NeZero M₂]
    (hg : 1 ≤ g) (hM₁ : L ≤ M₁) (hM₂ : L ≤ M₂) (A : PEPS2DTensor g n)
    (x : ZMod M₁) (y : ZMod M₂) (ψ : TorusSpace2D g M₁ M₂) :
    0 ≤ (@inner ℂ _ _ ψ (pepsLocalTerm2D (L := L) A x y ψ)).re := by
  rw [pepsLocalTerm2D_inner_eq hg hM₁ hM₂]
  have hcard : 0 ≤ (1 / (Fintype.card (Fin L × Fin L → Fin g) : ℝ)) := by positivity
  have h1 : (1 / (Fintype.card (Fin L × Fin L → Fin g) : ℂ)) =
      ((1 / (Fintype.card (Fin L × Fin L → Fin g) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, Complex.re_ofReal_mul]
  refine mul_nonneg hcard ?_
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun σ _ ↦ by
    rw [inner_starProjection_self_eq_norm_sq, Complex.ofReal_re]; exact sq_nonneg _

/-- The 2D parent Hamiltonian is positive semidefinite:
`0 ≤ (@inner ℂ _ _ ψ (pepsParentHamiltonian2D A ψ)).re`. -/
theorem pepsParentHamiltonian2D_inner_self_nonneg {g n M₁ M₂ L : ℕ} [NeZero M₁] [NeZero M₂]
    (hg : 1 ≤ g) (hM₁ : L ≤ M₁) (hM₂ : L ≤ M₂) (A : PEPS2DTensor g n) (ψ : TorusSpace2D g M₁ M₂) :
    0 ≤ (@inner ℂ _ _ ψ (pepsParentHamiltonian2D (L := L) A ψ)).re := by
  simp only [pepsParentHamiltonian2D, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  exact Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    pepsLocalTerm2D_inner_self_nonneg hg hM₁ hM₂ A x y ψ

/-- Characterization of the kernel of a local projector `pepsLocalTerm2D A x y`:
`P^⊥_{(x, y)} ψ = 0` iff every local `L × L` patch slice around `(x, y)` lies in
`LinearMap.range (pepsSquareGamma2D A)`. -/
theorem pepsLocalTerm2D_eq_zero_iff {g n M₁ M₂ L : ℕ} [NeZero M₁] [NeZero M₂]
    (hg : 1 ≤ g) (hM₁ : L ≤ M₁) (hM₂ : L ≤ M₂) (A : PEPS2DTensor g n)
    (x : ZMod M₁) (y : ZMod M₂) (ψ : TorusSpace2D g M₁ M₂) :
    pepsLocalTerm2D (L := L) A x y ψ = 0 ↔
      ∀ σ : ZMod M₁ × ZMod M₂ → Fin g,
        (fun α : Fin L × Fin L → Fin g ↦ ψ.ofLp (patchUpdate2D (L := L) x y σ α)) ∈
          LinearMap.range (pepsSquareGamma2D (L := L) A) := by
  have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
  constructor
  · intro h0 σ
    have hinner := pepsLocalTerm2D_inner_eq hg hM₁ hM₂ A x y ψ ψ
    rw [h0, inner_zero_right] at hinner
    have hcard_ne : (1 / (Fintype.card (Fin L × Fin L → Fin g) : ℂ)) ≠ 0 := by
      rw [one_div]; exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hsum0 : (∑ τ : ZMod M₁ × ZMod M₂ → Fin g,
        @inner ℂ (PatchSpace2D g L) _
          (WithLp.toLp 2 fun α : Fin L × Fin L → Fin g ↦
            ψ.ofLp (patchUpdate2D (L := L) x y τ α))
          ((pepsPatchSubmodule2D (L := L) A)ᗮ.starProjection
            (WithLp.toLp 2 fun α : Fin L × Fin L → Fin g ↦
              ψ.ofLp (patchUpdate2D (L := L) x y τ α)))) = 0 :=
      (mul_eq_zero.mp hinner.symm).resolve_left hcard_ne
    have hre0 := congr_arg Complex.re hsum0
    rw [Complex.re_sum, Complex.zero_re] at hre0
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦ by
      rw [inner_starProjection_self_eq_norm_sq, Complex.ofReal_re]
      exact sq_nonneg _).mp hre0 σ (Finset.mem_univ σ)
    rw [inner_starProjection_self_eq_norm_sq, Complex.ofReal_re] at hterm0
    have hp0 : (pepsPatchSubmodule2D (L := L) A)ᗮ.starProjection
        (WithLp.toLp 2 fun α : Fin L × Fin L → Fin g ↦
          ψ.ofLp (patchUpdate2D (L := L) x y σ α)) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hterm0)
    have hmem_orth : (WithLp.toLp 2 fun α : Fin L × Fin L → Fin g ↦
          ψ.ofLp (patchUpdate2D (L := L) x y σ α)) ∈
        (pepsPatchSubmodule2D (L := L) A)ᗮᗮ :=
      (Submodule.starProjection_apply_eq_zero_iff (K := (pepsPatchSubmodule2D (L := L) A)ᗮ)).mp hp0
    rw [Submodule.orthogonal_orthogonal] at hmem_orth
    rcases hmem_orth with ⟨v, hv, heq⟩
    have hv' : v =
        fun α : Fin L × Fin L → Fin g ↦ ψ.ofLp (patchUpdate2D (L := L) x y σ α) :=
      congr_arg WithLp.ofLp heq
    rw [← hv']; exact hv
  · intro hall
    ext σ
    rcases hall σ with ⟨X, hX⟩
    have hmem : (WithLp.toLp 2 fun α : Fin L × Fin L → Fin g ↦
          ψ.ofLp (patchUpdate2D (L := L) x y σ α)) ∈
        pepsPatchSubmodule2D (L := L) A :=
      ⟨pepsSquareGamma2D (L := L) A X, ⟨X, rfl⟩, by ext α; exact congr_fun hX α⟩
    have hp0 := Submodule.starProjection_orthogonal_apply_eq_zero hmem
    change ((pepsPatchSubmodule2D (L := L) A)ᗮ.starProjection _).ofLp _ = 0
    rw [hp0]; rfl

/-- Frustration-free ground-state characterization: `pepsParentHamiltonian2D (L := L) A ψ = 0` iff
for every torus site `(x, y)` and configuration `σ`, the `L × L` patch slice lies in
`LinearMap.range (pepsSquareGamma2D (L := L) A)`. -/
theorem pepsParentHamiltonian2D_apply_eq_zero_iff {g n M₁ M₂ L : ℕ} [NeZero M₁] [NeZero M₂]
    (hg : 1 ≤ g) (hM₁ : L ≤ M₁) (hM₂ : L ≤ M₂) (A : PEPS2DTensor g n) (ψ : TorusSpace2D g M₁ M₂) :
    pepsParentHamiltonian2D (L := L) A ψ = 0 ↔
      ∀ (x : ZMod M₁) (y : ZMod M₂) (σ : ZMod M₁ × ZMod M₂ → Fin g),
        (fun α : Fin L × Fin L → Fin g ↦ ψ.ofLp (patchUpdate2D (L := L) x y σ α)) ∈
          LinearMap.range (pepsSquareGamma2D (L := L) A) := by
  constructor
  · intro h0 x y
    rw [← pepsLocalTerm2D_eq_zero_iff hg hM₁ hM₂ A x y ψ]
    have hinner : (@inner ℂ _ _ ψ (pepsParentHamiltonian2D (L := L) A ψ)).re = 0 := by
      rw [h0, inner_zero_right, Complex.zero_re]
    simp only [pepsParentHamiltonian2D, LinearMap.sum_apply, inner_sum, Complex.re_sum] at hinner
    have hx := (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
      Finset.sum_nonneg fun y' _ ↦ pepsLocalTerm2D_inner_self_nonneg hg hM₁ hM₂ A x' y' ψ).mp
      hinner x (Finset.mem_univ x)
    have hxy := (Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦
      pepsLocalTerm2D_inner_self_nonneg hg hM₁ hM₂ A x y' ψ).mp hx y (Finset.mem_univ y)
    rw [pepsLocalTerm2D_inner_eq hg hM₁ hM₂] at hxy
    have hcard_pos : 0 < (1 / (Fintype.card (Fin L × Fin L → Fin g) : ℝ)) := by
      have : Nonempty (Fin g) := ⟨⟨0, hg⟩⟩
      positivity
    have h1 : (1 / (Fintype.card (Fin L × Fin L → Fin g) : ℂ)) =
        ((1 / (Fintype.card (Fin L × Fin L → Fin g) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.re_ofReal_mul] at hxy
    have hsum0 := (mul_eq_zero.mp hxy).resolve_left (ne_of_gt hcard_pos)
    rw [Complex.re_sum] at hsum0
    ext σ
    have hσ := (Finset.sum_eq_zero_iff_of_nonneg fun τ _ ↦ by
      rw [inner_starProjection_self_eq_norm_sq, Complex.ofReal_re]
      exact sq_nonneg _).mp hsum0 σ (Finset.mem_univ σ)
    rw [inner_starProjection_self_eq_norm_sq, Complex.ofReal_re] at hσ
    have hp0 : (pepsPatchSubmodule2D (L := L) A)ᗮ.starProjection
        (WithLp.toLp 2 fun α : Fin L × Fin L → Fin g ↦
          ψ.ofLp (patchUpdate2D (L := L) x y σ α)) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hσ)
    change ((pepsPatchSubmodule2D (L := L) A)ᗮ.starProjection _).ofLp _ = 0
    rw [hp0]; rfl
  · intro hall
    simp only [pepsParentHamiltonian2D, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
      (pepsLocalTerm2D_eq_zero_iff hg hM₁ hM₂ A x y ψ).mpr (hall x y)

private lemma sum_piSplitCompl {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] {β : Type*} [AddCommMonoid β] (f : (α → Fin n) → β) :
    (∑ h : α → Fin n, f h) =
      ∑ h_in : {a // P a} → Fin n, ∑ h_out : {a // ¬ P a} → Fin n,
        f (fun a ↦ if ha : P a then h_in ⟨a, ha⟩ else h_out ⟨a, ha⟩) := by
  classical
  let e : (α → Fin n) ≃ ({a // P a} → Fin n) × ({a // ¬ P a} → Fin n) :=
    { toFun := fun h ↦ (fun a ↦ h a.1, fun a ↦ h a.1)
      invFun := fun p a ↦ if ha : P a then p.1 ⟨a, ha⟩ else p.2 ⟨a, ha⟩
      left_inv := fun h ↦ funext fun a ↦ by dsimp; split_ifs <;> rfl
      right_inv := fun p ↦ Prod.ext
        (funext fun ⟨a, ha⟩ ↦ by dsimp; rw [dite_eq_left ha])
        (funext fun ⟨a, ha⟩ ↦ by dsimp; rw [dite_eq_right ha]) }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rfl

/-- Shared 1D interior-bond contraction helper along a torus strip of length `L ≤ M`. -/
private lemma sum_torus_strip_eq_line {α_idx : Type*} [Fintype α_idx] [DecidableEq α_idx]
    {n M L : ℕ} [NeZero M] (hML : L ≤ M) (x₀ : ZMod M)
    (inSet : Set (α_idx × ZMod M)) [DecidablePred (· ∈ inSet)]
    (hin_iff : ∀ q : α_idx × ZMod M,
      q ∈ inSet ↔ ∃ j : Fin (L - 1), q.2 = x₀ + ((j.1 + 1 : ℕ) : ZMod M))
    (hnot₀ : ∀ i : α_idx, (i, x₀) ∉ inSet)
    (hnotL : ∀ i : α_idx, (i, x₀ + (L : ZMod M)) ∉ inSet)
    (h_out : {q // q ∉ inSet} → Fin n)
    (F : (α_idx → Fin (L + 1) → Fin n) → ℂ) :
    (∑ h_in : {q // q ∈ inSet} → Fin n,
      F (fun i t ↦
        let q : α_idx × ZMod M := (i, x₀ + (t.1 : ZMod M))
        if hq : q ∈ inSet then h_in ⟨q, hq⟩ else h_out ⟨q, hq⟩)) =
    ∑ h : α_idx → Fin (L + 1) → Fin n,
      if ∀ i : α_idx,
          h i 0 = h_out ⟨(i, x₀), hnot₀ i⟩ ∧
          h i (Fin.last L) = h_out ⟨(i, x₀ + (L : ZMod M)), hnotL i⟩ then
        F h
      else 0 := by
  classical
  refine Finset.sum_bij_ne_zero
    (fun h_in _ _ i t ↦
      let q : α_idx × ZMod M := (i, x₀ + (t.1 : ZMod M))
      if hq : q ∈ inSet then h_in ⟨q, hq⟩ else h_out ⟨q, hq⟩)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun h₁ _ _ h₂ _ _ heq ↦ funext fun ⟨⟨i, u⟩, hq⟩ ↦ by
      rcases (hin_iff (i, u)).mp hq with ⟨j, rfl⟩
      have h1 := congr_fun (congr_fun heq i) ⟨j.1 + 1, by omega⟩
      dsimp at h1; rwa [dite_eq_left hq, dite_eq_left hq] at h1)
    (fun h _ hh0 ↦ by
      have hbdry : ∀ i : α_idx,
          h i 0 = h_out ⟨(i, x₀), hnot₀ i⟩ ∧
          h i (Fin.last L) = h_out ⟨(i, x₀ + (L : ZMod M)), hnotL i⟩ := by
        by_contra hnb; exact hh0 (ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hnb)
      let h_in : {q // q ∈ inSet} → Fin n := fun q ↦
        h q.1.1 ⟨(Classical.choose ((hin_iff q.1).mp q.2)).1 + 1, by omega⟩
      have hmatch : (fun i (t : Fin (L + 1)) ↦
          let q : α_idx × ZMod M := (i, x₀ + (t.1 : ZMod M))
          if hq : q ∈ inSet then h_in ⟨q, hq⟩ else h_out ⟨q, hq⟩) = h := by
        refine funext fun i ↦ funext fun t ↦ ?_
        rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
        · simp only [Fin.val_zero, Nat.cast_zero, add_zero, dite_eq_right (hnot₀ i)]
          exact (hbdry i).1.symm
        · have ht_le : t'.1 ≤ L - 1 := by omega
          rcases Nat.eq_or_lt_of_le ht_le with ht_eq | ht_lt
          · have hlast : t'.succ = Fin.last L := Fin.ext (by simp [ht_eq]; omega)
            rw [hlast]
            simp only [Fin.val_last, dite_eq_right (hnotL i)]
            exact (hbdry i).2.symm
          · have hq : (i, x₀ + (t'.succ.1 : ZMod M)) ∈ inSet :=
              (hin_iff _).mpr ⟨⟨t'.1, ht_lt⟩, by simp [Fin.val_succ]⟩
            simp only [dite_eq_left hq]
            have hspec := Classical.choose_spec ((hin_iff _).mp hq)
            have hj_eq : (Classical.choose ((hin_iff _).mp hq)).1 = t'.1 := by
              have hv := congr_arg ZMod.val (add_left_cancel hspec)
              have hlt1 : (Classical.choose ((hin_iff _).mp hq)).1 + 1 < M := by
                have := (Classical.choose ((hin_iff _).mp hq)).2; omega
              have hlt2 : t'.1 + 1 < M := by omega
              simp only [Fin.val_succ, ZMod.val_natCast_of_lt hlt2,
                ZMod.val_natCast_of_lt hlt1] at hv
              omega
            dsimp [h_in]; congr 1; exact Fin.ext (by dsimp; omega)
      refine ⟨h_in, Finset.mem_univ _, fun hzero ↦ ?_, hmatch⟩
      rw [hmatch] at hzero
      rw [ite_eq_left_iff.mpr (fun h1 ↦ absurd hbdry h1)] at hh0; exact hh0 hzero)
    (fun h_in _ _ ↦ by
      have hbdry : ∀ i : α_idx,
          (let q : α_idx × ZMod M := (i, x₀ + ((0 : Fin (L + 1)).1 : ZMod M))
           if hq : q ∈ inSet then h_in ⟨q, hq⟩ else h_out ⟨q, hq⟩) =
            h_out ⟨(i, x₀), hnot₀ i⟩ ∧
          (let q : α_idx × ZMod M := (i, x₀ + ((Fin.last L).1 : ZMod M))
           if hq : q ∈ inSet then h_in ⟨q, hq⟩ else h_out ⟨q, hq⟩) =
            h_out ⟨(i, x₀ + (L : ZMod M)), hnotL i⟩ := by
        intro i
        simp only [Fin.val_zero, Nat.cast_zero, add_zero, Fin.val_last,
          dite_eq_right (hnot₀ i), dite_eq_right (hnotL i)]
        exact ⟨trivial, trivial⟩
      rw [ite_eq_left_iff.mpr (fun h1 ↦ absurd hbdry h1)])

/-- The 2D PEPS torus state `pepsZModTorusVec2D A` is annihilated by every local projection
term `pepsLocalTerm2D A x y` (`1 ≤ g`, `L ≤ M₁`, `L ≤ M₂`). -/
theorem pepsLocalTerm2D_apply_torusVec_eq_zero {g n M₁ M₂ L : ℕ} [NeZero M₁] [NeZero M₂]
    (hg : 1 ≤ g) (hM₁ : L ≤ M₁) (hM₂ : L ≤ M₂) (A : PEPS2DTensor g n)
    (x : ZMod M₁) (y : ZMod M₂) :
    pepsLocalTerm2D (L := L) A x y (pepsZModTorusVec2D A) = 0 := by
  classical
  rw [pepsLocalTerm2D_eq_zero_iff hg hM₁ hM₂]
  intro σ
  let inH : Set (ZMod M₁ × ZMod M₂) :=
    {z | ∃ i : Fin L, ∃ j : Fin (L - 1),
      z = (x + (i.1 : ZMod M₁), y + ((j.1 + 1 : ℕ) : ZMod M₂))}
  let inV : Set (ZMod M₁ × ZMod M₂) :=
    {z | ∃ i : Fin (L - 1), ∃ j : Fin L,
      z = (x + ((i.1 + 1 : ℕ) : ZMod M₁), y + (j.1 : ZMod M₂))}
  let inPatch : Set (ZMod M₁ × ZMod M₂) := Set.range (patchCoord2D (L := L) x y)
  have hnotH_bdry : ∀ i : Fin L,
      (x + (i.1 : ZMod M₁), y) ∉ inH ∧ (x + (i.1 : ZMod M₁), y + (L : ZMod M₂)) ∉ inH := by
    intro i; constructor
    · rintro ⟨i', j', h1⟩
      have hj' : j'.1 < L - 1 := j'.2
      have hsnd : y = y + ((j'.1 + 1 : ℕ) : ZMod M₂) := congr_arg Prod.snd h1
      have hval := congr_arg ZMod.val (add_left_cancel (hsnd.symm.trans (add_zero y).symm))
      have hlt : j'.1 + 1 < M₂ := lt_of_lt_of_le (by omega) hM₂
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval; omega
    · rintro ⟨i', j', h1⟩
      have hj' : j'.1 < L - 1 := j'.2
      have hsnd : y + (L : ZMod M₂) = y + ((j'.1 + 1 : ℕ) : ZMod M₂) := congr_arg Prod.snd h1
      have hval := congr_arg ZMod.val (add_left_cancel hsnd)
      have hlt2 : j'.1 + 1 < M₂ := by omega
      rcases eq_or_lt_of_le hM₂ with rfl | hlt1
      · rw [ZMod.natCast_self, ZMod.val_zero, ZMod.val_natCast_of_lt hlt2] at hval; omega
      · rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval; omega
  have hnotV_bdry : ∀ j : Fin L,
      (x, y + (j.1 : ZMod M₂)) ∉ inV ∧ (x + (L : ZMod M₁), y + (j.1 : ZMod M₂)) ∉ inV := by
    intro j; constructor
    · rintro ⟨i', j', h1⟩
      have hi' : i'.1 < L - 1 := i'.2
      have hfst : x = x + ((i'.1 + 1 : ℕ) : ZMod M₁) := congr_arg Prod.fst h1
      have hval := congr_arg ZMod.val (add_left_cancel (hfst.symm.trans (add_zero x).symm))
      have hlt : i'.1 + 1 < M₁ := lt_of_lt_of_le (by omega) hM₁
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval; omega
    · rintro ⟨i', j', h1⟩
      have hi' : i'.1 < L - 1 := i'.2
      have hfst : x + (L : ZMod M₁) = x + ((i'.1 + 1 : ℕ) : ZMod M₁) := congr_arg Prod.fst h1
      have hval := congr_arg ZMod.val (add_left_cancel hfst)
      have hlt2 : i'.1 + 1 < M₁ := by omega
      rcases eq_or_lt_of_le hM₁ with rfl | hlt1
      · rw [ZMod.natCast_self, ZMod.val_zero, ZMod.val_natCast_of_lt hlt2] at hval; omega
      · rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval; omega
  let splH (h_in : {z // z ∈ inH} → Fin n) (h_out : {z // z ∉ inH} → Fin n) :
      ZMod M₁ × ZMod M₂ → Fin n := fun z ↦ if hz : z ∈ inH then h_in ⟨z, hz⟩ else h_out ⟨z, hz⟩
  let splV (v_in : {z // z ∈ inV} → Fin n) (v_out : {z // z ∉ inV} → Fin n) :
      ZMod M₁ × ZMod M₂ → Fin n := fun z ↦ if hz : z ∈ inV then v_in ⟨z, hz⟩ else v_out ⟨z, hz⟩
  let bOf : ({z // z ∉ inH} → Fin n) → ({z // z ∉ inV} → Fin n) → PEPS2DBdryIdx n L L :=
    fun h_out v_out ↦
      (fun i : Fin L ↦ h_out ⟨(x + (i.1 : ZMod M₁), y), (hnotH_bdry i).1⟩,
       fun i : Fin L ↦ h_out ⟨(x + (i.1 : ZMod M₁), y + (L : ZMod M₂)), (hnotH_bdry i).2⟩,
       fun j : Fin L ↦ v_out ⟨(x, y + (j.1 : ZMod M₂)), (hnotV_bdry j).1⟩,
       fun j : Fin L ↦ v_out ⟨(x + (L : ZMod M₁), y + (j.1 : ZMod M₂)), (hnotV_bdry j).2⟩)
  let extWeight : ({z // z ∉ inH} → Fin n) → ({z // z ∉ inV} → Fin n) → ℂ :=
    fun h_out v_out ↦
      ∏ q ∈ (Finset.univ.filter (fun z : ZMod M₁ × ZMod M₂ ↦ z ∉ inPatch)).attach,
        have hzP : q.1 ∉ inPatch := (Finset.mem_filter.mp q.2).2
        A.coeff (σ q.1)
          (if hz : q.1 ∈ inH then by
            exfalso; rcases hz with ⟨i, j, hq⟩
            exact hzP ⟨(i, ⟨j.1 + 1, by omega⟩), hq.symm⟩
           else h_out ⟨q.1, hz⟩)
          (if hz : (q.1.1, q.1.2 + 1) ∈ inH then by
            exfalso; rcases hz with ⟨i, j, heq⟩; apply hzP
            refine ⟨(i, ⟨j.1, by omega⟩), Prod.ext (congr_arg Prod.fst heq).symm ?_⟩
            have hsnd : q.1.2 + 1 = y + ((j.1 + 1 : ℕ) : ZMod M₂) := congr_arg Prod.snd heq
            dsimp [patchCoord2D]
            exact add_right_cancel (by simpa [Nat.cast_add, add_assoc] using hsnd.symm)
           else h_out ⟨(q.1.1, q.1.2 + 1), hz⟩)
          (if hz : q.1 ∈ inV then by
            exfalso; rcases hz with ⟨i, j, hq⟩
            exact hzP ⟨(⟨i.1 + 1, by omega⟩, j), hq.symm⟩
           else v_out ⟨q.1, hz⟩)
          (if hz : (q.1.1 + 1, q.1.2) ∈ inV then by
            exfalso; rcases hz with ⟨i, j, heq⟩; apply hzP
            refine ⟨(⟨i.1, by omega⟩, j), Prod.ext ?_ (congr_arg Prod.snd heq).symm⟩
            have hfst : q.1.1 + 1 = x + ((i.1 + 1 : ℕ) : ZMod M₁) := congr_arg Prod.fst heq
            dsimp [patchCoord2D]
            exact add_right_cancel (by simpa [Nat.cast_add, add_assoc] using hfst.symm)
           else v_out ⟨(q.1.1 + 1, q.1.2), hz⟩)
  refine ⟨fun b ↦ ∑ h_out : {z // z ∉ inH} → Fin n, ∑ v_out : {z // z ∉ inV} → Fin n,
    if bOf h_out v_out = b then extWeight h_out v_out else 0, ?_⟩
  ext α
  dsimp [pepsSquareGamma2D_apply, pepsZModTorusVec2D, WithLp.toLp]
  rw [sum_piSplitCompl (fun z ↦ z ∈ inH)]
  simp_rw [sum_piSplitCompl (fun z ↦ z ∈ inV)]
  have hterm_split : ∀ h_in h_out v_in v_out,
      (∏ i : ZMod M₁, ∏ j : ZMod M₂,
        A.coeff (patchUpdate2D (L := L) x y σ α (i, j))
          (splH h_in h_out (i, j)) (splH h_in h_out (i, j + 1))
          (splV v_in v_out (i, j)) (splV v_in v_out (i + 1, j))) =
      extWeight h_out v_out *
        (∏ i : Fin L, ∏ j : Fin L,
          A.coeff (α (i, j))
            (splH h_in h_out (patchCoord2D (L := L) x y (i, j)))
            (splH h_in h_out (patchCoord2D (L := L) x y (i, j) + (0, 1)))
            (splV v_in v_out (patchCoord2D (L := L) x y (i, j)))
            (splV v_in v_out (patchCoord2D (L := L) x y (i, j) + (1, 0)))) := by
    intro h_in h_out v_in v_out
    rw [← Fintype.prod_prod_type',
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun z ↦ z ∈ inPatch), mul_comm]
    congr 1
    · dsimp [extWeight]; rw [← Finset.prod_attach]
      refine Finset.prod_congr rfl fun ⟨z, hzMem⟩ _ ↦ ?_
      have hzP : z ∉ inPatch := (Finset.mem_filter.mp hzMem).2
      rw [patchUpdate2D_of_not_mem x y σ α hzP]
      dsimp [splH, splV]; congr 1
      · by_cases h : z ∈ inH
        · exfalso; rcases h with ⟨i, j, rfl⟩; exact hzP ⟨(i, ⟨j.1 + 1, by omega⟩), rfl⟩
        · simp [h]
      · by_cases h : (z.1, z.2 + 1) ∈ inH
        · exfalso; rcases h with ⟨i, j, heq⟩; apply hzP
          refine ⟨(i, ⟨j.1, by omega⟩), Prod.ext (congr_arg Prod.fst heq).symm ?_⟩
          have hsnd : z.2 + 1 = y + ((j.1 + 1 : ℕ) : ZMod M₂) := congr_arg Prod.snd heq
          dsimp [patchCoord2D]
          exact add_right_cancel (by simpa [Nat.cast_add, add_assoc] using hsnd.symm)
        · simp [h]
      · by_cases h : z ∈ inV
        · exfalso; rcases h with ⟨i, j, rfl⟩; exact hzP ⟨(⟨i.1 + 1, by omega⟩, j), rfl⟩
        · simp [h]
      · by_cases h : (z.1 + 1, z.2) ∈ inV
        · exfalso; rcases h with ⟨i, j, heq⟩; apply hzP
          refine ⟨(⟨i.1, by omega⟩, j), Prod.ext ?_ (congr_arg Prod.snd heq).symm⟩
          have hfst : z.1 + 1 = x + ((i.1 + 1 : ℕ) : ZMod M₁) := congr_arg Prod.fst heq
          dsimp [patchCoord2D]
          exact add_right_cancel (by simpa [Nat.cast_add, add_assoc] using hfst.symm)
        · simp [h]
    · rw [← Fintype.prod_prod_type']
      refine (Finset.prod_bij
        (s := (Finset.univ : Finset (Fin L × Fin L)))
        (t := Finset.univ.filter (fun z : ZMod M₁ × ZMod M₂ ↦ z ∈ inPatch))
        (fun p _ ↦ patchCoord2D (L := L) x y p)
        (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, rfl⟩⟩)
        (fun p _ q _ hpq ↦ patchCoord2D_injective hM₁ hM₂ x y hpq)
        (fun z hz ↦ by
          obtain ⟨p, rfl⟩ := (Finset.mem_filter.mp hz).2
          exact ⟨p, Finset.mem_univ _, rfl⟩)
        (fun p _ ↦ by
          rw [patchUpdate2D_patchCoord hM₁ hM₂]
          simp only [patchCoord2D, Prod.mk.eta, Prod.mk_add_mk, add_zero])).symm
  have hinner_H : ∀ h_out v_in v_out,
      (∑ h_in, ∏ i : Fin L, ∏ j : Fin L,
        A.coeff (α (i, j))
          (splH h_in h_out (patchCoord2D (L := L) x y (i, j)))
          (splH h_in h_out (patchCoord2D (L := L) x y (i, j) + (0, 1)))
          (splV v_in v_out (patchCoord2D (L := L) x y (i, j)))
          (splV v_in v_out (patchCoord2D (L := L) x y (i, j) + (1, 0)))) =
      ∑ h : Fin L × Fin (L + 1) → Fin n,
        if ∀ i : Fin L, h (i, 0) = (bOf h_out v_out).1 i ∧
            h (i, Fin.last L) = (bOf h_out v_out).2.1 i then
          ∏ i : Fin L, ∏ j : Fin L,
            A.coeff (α (i, j)) (h (i, j.castSucc)) (h (i, j.succ))
              (splV v_in v_out (patchCoord2D (L := L) x y (i, j)))
              (splV v_in v_out (patchCoord2D (L := L) x y (i, j) + (1, 0)))
        else 0 := by
    intro h_out v_in v_out
    let eInH : {q : Fin L × ZMod M₂ // (x + (q.1.1 : ZMod M₁), q.2) ∈ inH} ≃ {z // z ∈ inH} :=
      { toFun := fun q ↦ ⟨(x + (q.1.1 : ZMod M₁), q.1.2), q.2⟩
        invFun := fun z ↦ ⟨(Classical.choose z.2, z.1.2), by
          rcases Classical.choose_spec z.2 with ⟨j, hq⟩
          have hf := congr_arg Prod.fst hq; dsimp at hf; rw [← hf]; exact z.2⟩
        left_inv := fun ⟨⟨i, u⟩, hq⟩ ↦ Subtype.ext (Prod.ext (Fin.ext (by
          have hf := congr_arg Prod.fst (Classical.choose_spec (Classical.choose_spec hq))
          have hv := (congr_arg ZMod.val (add_left_cancel hf)).symm
          rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le (Classical.choose hq).2 hM₁),
            ZMod.val_natCast_of_lt (lt_of_lt_of_le i.2 hM₁)] at hv)) rfl)
        right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (Prod.ext
          (congr_arg Prod.fst (Classical.choose_spec (Classical.choose_spec hz))).symm rfl) }
    rw [← Equiv.sum_comp (Equiv.piCongrLeft (fun _ ↦ Fin n) eInH)]
    have hstep := sum_torus_strip_eq_line (α_idx := Fin L) hM₂ y
      {q : Fin L × ZMod M₂ | (x + (q.1.1 : ZMod M₁), q.2) ∈ inH}
      (fun q ↦ ⟨fun ⟨i', j', hq⟩ ↦ ⟨j', congr_arg Prod.snd hq⟩,
        fun ⟨j', hq⟩ ↦ ⟨q.1, j', Prod.ext rfl hq⟩⟩)
      (fun i ↦ (hnotH_bdry i).1) (fun i ↦ (hnotH_bdry i).2)
      (fun q ↦ h_out ⟨(x + (q.1.1 : ZMod M₁), q.1.2), q.2⟩)
      (fun h : Fin L → Fin (L + 1) → Fin n ↦
        (∏ i : Fin L, ∏ j : Fin L,
          A.coeff (α (i, j)) (h i j.castSucc) (h i j.succ)
            (splV v_in v_out (patchCoord2D (L := L) x y (i, j)))
            (splV v_in v_out (patchCoord2D (L := L) x y (i, j) + (1, 0))) : ℂ))
    calc
      (∑ x_1, ∏ i : Fin L, ∏ j : Fin L,
        A.coeff (α (i, j))
          (splH ((Equiv.piCongrLeft (fun _ ↦ Fin n) eInH) x_1) h_out
            (patchCoord2D (L := L) x y (i, j)))
          (splH ((Equiv.piCongrLeft (fun _ ↦ Fin n) eInH) x_1) h_out
            (patchCoord2D (L := L) x y (i, j) + (0, 1)))
          (splV v_in v_out (patchCoord2D (L := L) x y (i, j)))
          (splV v_in v_out (patchCoord2D (L := L) x y (i, j) + (1, 0))))
      _ = ∑ h : Fin L → Fin (L + 1) → Fin n,
            if ∀ i : Fin L,
                h i 0 = h_out ⟨(x + (i.1 : ZMod M₁), y), (hnotH_bdry i).1⟩ ∧
                h i (Fin.last L) =
                  h_out ⟨(x + (i.1 : ZMod M₁), y + (L : ZMod M₂)), (hnotH_bdry i).2⟩ then
              ∏ i : Fin L, ∏ j : Fin L,
                A.coeff (α (i, j)) (h i j.castSucc) (h i j.succ)
                  (splV v_in v_out (patchCoord2D (L := L) x y (i, j)))
                  (splV v_in v_out (patchCoord2D (L := L) x y (i, j) + (1, 0)))
            else 0 := by
          convert hstep using 2
          · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
            dsimp [splH, patchCoord2D]
            simp only [Nat.cast_add, Nat.cast_one, add_assoc, add_zero]
            congr 1 <;> (split_ifs with hq <;>
              [exact Equiv.piCongrLeft_apply_apply (fun _ ↦ Fin n) eInH _ ⟨(i, _), hq⟩; rfl])
          · simp
      _ = ∑ h : Fin L × Fin (L + 1) → Fin n,
            if ∀ i : Fin L, h (i, 0) = (bOf h_out v_out).1 i ∧
                h (i, Fin.last L) = (bOf h_out v_out).2.1 i then
              ∏ i : Fin L, ∏ j : Fin L,
                A.coeff (α (i, j)) (h (i, j.castSucc)) (h (i, j.succ))
                  (splV v_in v_out (patchCoord2D (L := L) x y (i, j)))
                  (splV v_in v_out (patchCoord2D (L := L) x y (i, j) + (1, 0)))
            else 0 := by
          rw [← Equiv.sum_comp (Equiv.curry (Fin L) (Fin (L + 1)) (Fin n)).symm]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          by_cases hh : ∀ i : Fin L,
              h i 0 = (bOf h_out v_out).1 i ∧ h i (Fin.last L) = (bOf h_out v_out).2.1 i
          · simp [hh, bOf]
          · simp [hh, bOf]
  have hinner_V : ∀ h_out v_out (h : Fin L × Fin (L + 1) → Fin n),
      (∑ v_in, ∏ i : Fin L, ∏ j : Fin L,
        A.coeff (α (i, j)) (h (i, j.castSucc)) (h (i, j.succ))
          (splV v_in v_out (patchCoord2D (L := L) x y (i, j)))
          (splV v_in v_out (patchCoord2D (L := L) x y (i, j) + (1, 0)))) =
      ∑ v : Fin (L + 1) × Fin L → Fin n,
        if ∀ j : Fin L, v (0, j) = (bOf h_out v_out).2.2.1 j ∧
            v (Fin.last L, j) = (bOf h_out v_out).2.2.2 j then
          ∏ i : Fin L, ∏ j : Fin L,
            A.coeff (α (i, j)) (h (i, j.castSucc)) (h (i, j.succ))
              (v (i.castSucc, j)) (v (i.succ, j))
        else 0 := by
    intro h_out v_out h
    let eInV : {q : Fin L × ZMod M₁ // (q.2, y + (q.1.1 : ZMod M₂)) ∈ inV} ≃ {z // z ∈ inV} :=
      { toFun := fun q ↦ ⟨(q.1.2, y + (q.1.1 : ZMod M₂)), q.2⟩
        invFun := fun z ↦ ⟨(Classical.choose (Classical.choose_spec z.2), z.1.1), by
          rcases Classical.choose_spec (Classical.choose_spec z.2) with hq
          have hs := congr_arg Prod.snd hq; dsimp at hs; rw [← hs]; exact z.2⟩
        left_inv := fun ⟨⟨j, u⟩, hq⟩ ↦ Subtype.ext (Prod.ext (Fin.ext (by
          have hs := congr_arg Prod.snd (Classical.choose_spec (Classical.choose_spec hq))
          have hv := (congr_arg ZMod.val (add_left_cancel hs)).symm
          rwa [ZMod.val_natCast_of_lt
              (lt_of_lt_of_le (Classical.choose (Classical.choose_spec hq)).2 hM₂),
            ZMod.val_natCast_of_lt (lt_of_lt_of_le j.2 hM₂)] at hv)) rfl)
        right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (Prod.ext rfl
          (congr_arg Prod.snd (Classical.choose_spec (Classical.choose_spec hz))).symm) }
    rw [← Equiv.sum_comp (Equiv.piCongrLeft (fun _ ↦ Fin n) eInV)]
    have hstep := sum_torus_strip_eq_line (α_idx := Fin L) hM₁ x
      {q : Fin L × ZMod M₁ | (q.2, y + (q.1.1 : ZMod M₂)) ∈ inV}
      (fun q ↦ ⟨fun ⟨i', j', hq⟩ ↦ ⟨i', congr_arg Prod.fst hq⟩,
        fun ⟨i', hq⟩ ↦ ⟨i', q.1, Prod.ext hq rfl⟩⟩)
      (fun j ↦ (hnotV_bdry j).1) (fun j ↦ (hnotV_bdry j).2)
      (fun q ↦ v_out ⟨(q.1.2, y + (q.1.1 : ZMod M₂)), q.2⟩)
      (fun v : Fin L → Fin (L + 1) → Fin n ↦
        ∏ i : Fin L, ∏ j : Fin L,
          A.coeff (α (i, j)) (h (i, j.castSucc)) (h (i, j.succ)) (v j i.castSucc) (v j i.succ))
    let eFlip : (Fin L → Fin (L + 1) → Fin n) ≃ (Fin (L + 1) × Fin L → Fin n) :=
      (Equiv.curry (Fin L) (Fin (L + 1)) (Fin n)).symm.trans
        (Equiv.piCongrLeft (fun _ ↦ Fin n) (Equiv.prodComm (Fin L) (Fin (L + 1))))
    calc
      (∑ x_1, ∏ i : Fin L, ∏ j : Fin L,
        A.coeff (α (i, j)) (h (i, j.castSucc)) (h (i, j.succ))
          (splV ((Equiv.piCongrLeft (fun _ ↦ Fin n) eInV) x_1) v_out
            (patchCoord2D (L := L) x y (i, j)))
          (splV ((Equiv.piCongrLeft (fun _ ↦ Fin n) eInV) x_1) v_out
            (patchCoord2D (L := L) x y (i, j) + (1, 0))))
      _ = ∑ v : Fin L → Fin (L + 1) → Fin n,
            if ∀ j : Fin L,
                v j 0 = v_out ⟨(x, y + (j.1 : ZMod M₂)), (hnotV_bdry j).1⟩ ∧
                v j (Fin.last L) =
                  v_out ⟨(x + (L : ZMod M₁), y + (j.1 : ZMod M₂)), (hnotV_bdry j).2⟩ then
              ∏ i : Fin L, ∏ j : Fin L,
                A.coeff (α (i, j)) (h (i, j.castSucc)) (h (i, j.succ)) (v j i.castSucc) (v j i.succ)
            else 0 := by
          convert hstep using 2
          · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
            dsimp [splV, patchCoord2D]
            simp only [Nat.cast_add, Nat.cast_one, add_assoc, add_zero]
            congr 1 <;> (split_ifs with hq <;>
              [exact Equiv.piCongrLeft_apply_apply (fun _ ↦ Fin n) eInV _ ⟨(j, _), hq⟩; rfl])
          · simp
      _ = ∑ v : Fin (L + 1) × Fin L → Fin n,
            if ∀ j : Fin L, v (0, j) = (bOf h_out v_out).2.2.1 j ∧
                v (Fin.last L, j) = (bOf h_out v_out).2.2.2 j then
              ∏ i : Fin L, ∏ j : Fin L,
                A.coeff (α (i, j)) (h (i, j.castSucc)) (h (i, j.succ))
                  (v (i.castSucc, j)) (v (i.succ, j))
            else 0 := by
          rw [← Equiv.sum_comp eFlip]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv : ∀ j : Fin L,
              v j 0 = (bOf h_out v_out).2.2.1 j ∧
              v j (Fin.last L) = (bOf h_out v_out).2.2.2 j
          · simp [hv, eFlip, Equiv.piCongrLeft_apply, Function.uncurry_apply_pair, bOf]
          · simp [hv, eFlip, Equiv.piCongrLeft_apply, Function.uncurry_apply_pair, bOf]
  have hsum4 :
      (∑ h_in, ∑ h_out, ∑ v_in, ∑ v_out,
        ∏ i : ZMod M₁, ∏ j : ZMod M₂,
          A.coeff (patchUpdate2D (L := L) x y σ α (i, j))
            (splH h_in h_out (i, j)) (splH h_in h_out (i, j + 1))
            (splV v_in v_out (i, j)) (splV v_in v_out (i + 1, j))) =
      ∑ h_in, ∑ h_out, ∑ v_in, ∑ v_out,
        extWeight h_out v_out *
          ∏ i : Fin L, ∏ j : Fin L,
            A.coeff (α (i, j))
              (splH h_in h_out (patchCoord2D (L := L) x y (i, j)))
              (splH h_in h_out (patchCoord2D (L := L) x y (i, j) + (0, 1)))
              (splV v_in v_out (patchCoord2D (L := L) x y (i, j)))
              (splV v_in v_out (patchCoord2D (L := L) x y (i, j) + (1, 0))) :=
    Finset.sum_congr rfl fun h_in _ ↦ Finset.sum_congr rfl fun h_out _ ↦
      Finset.sum_congr rfl fun v_in _ ↦ Finset.sum_congr rfl fun v_out _ ↦
        hterm_split h_in h_out v_in v_out
  rw [hsum4]
  symm
  calc
    (∑ h_in, ∑ h_out, ∑ v_in, ∑ v_out,
      extWeight h_out v_out *
        ∏ i : Fin L, ∏ j : Fin L,
          A.coeff (α (i, j))
            (splH h_in h_out (patchCoord2D (L := L) x y (i, j)))
            (splH h_in h_out (patchCoord2D (L := L) x y (i, j) + (0, 1)))
            (splV v_in v_out (patchCoord2D (L := L) x y (i, j)))
            (splV v_in v_out (patchCoord2D (L := L) x y (i, j) + (1, 0))))
    _ = ∑ h_out : {z // z ∉ inH} → Fin n, ∑ v_out : {z // z ∉ inV} → Fin n,
          extWeight h_out v_out * pepsSquareContract A (bOf h_out v_out) α := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h_out _ ↦ ?_
        have hswap : ∀ f : ({z // z ∈ inH} → Fin n) → ({z // z ∈ inV} → Fin n) →
            ({z // z ∉ inV} → Fin n) → ℂ,
            (∑ h_in, ∑ v_in, ∑ v_out, f h_in v_in v_out) =
              ∑ v_out, ∑ v_in, ∑ h_in, f h_in v_in v_out := by
          intro f
          calc
            (∑ h_in, ∑ v_in, ∑ v_out, f h_in v_in v_out) =
              ∑ v_in, ∑ h_in, ∑ v_out, f h_in v_in v_out := Finset.sum_comm
            _ = ∑ v_in, ∑ v_out, ∑ h_in, f h_in v_in v_out :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ v_out, ∑ v_in, ∑ h_in, f h_in v_in v_out := Finset.sum_comm
        rw [hswap]; refine Finset.sum_congr rfl fun v_out _ ↦ ?_
        simp_rw [← Finset.mul_sum]; congr 1
        simp_rw [hinner_H h_out _ v_out]; rw [Finset.sum_comm]
        simp_rw [pepsSquareContract_def, pepsRectContract_def]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        by_cases hbh : ∀ i : Fin L, h (i, 0) = (bOf h_out v_out).1 i ∧
            h (i, Fin.last L) = (bOf h_out v_out).2.1 i
        · simp [hbh, hinner_V h_out v_out h]
        · simp [hbh]
    _ = ∑ b : PEPS2DBdryIdx n L L,
          (∑ h_out, ∑ v_out, if bOf h_out v_out = b then extWeight h_out v_out else 0) *
            pepsSquareContract A b α := by
        simp_rw [Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h_out _ ↦ ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v_out _ ↦ ?_
        rw [Finset.sum_eq_single (bOf h_out v_out)
          (fun b _ hne ↦ by rw [ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 (Ne.symm hne)), zero_mul])
          (fun hm ↦ absurd (Finset.mem_univ _) hm), ite_eq_left_iff.mpr fun h1 ↦ absurd rfl h1]

/-- The 2D PEPS torus state `pepsZModTorusVec2D A` is a zero-energy ground state of
`pepsParentHamiltonian2D A` (`1 ≤ g`, `L ≤ M₁`, `L ≤ M₂`). -/
theorem pepsParentHamiltonian2D_apply_torusVec_eq_zero {g n M₁ M₂ L : ℕ} [NeZero M₁] [NeZero M₂]
    (hg : 1 ≤ g) (hM₁ : L ≤ M₁) (hM₂ : L ≤ M₂) (A : PEPS2DTensor g n) :
    pepsParentHamiltonian2D (L := L) A (pepsZModTorusVec2D (M₁ := M₁) (M₂ := M₂) A) = 0 := by
  simp only [pepsParentHamiltonian2D, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
    pepsLocalTerm2D_apply_torusVec_eq_zero hg hM₁ hM₂ A x y

end ParentHamiltonian2D

end Papers.arxiv_2301_08241
