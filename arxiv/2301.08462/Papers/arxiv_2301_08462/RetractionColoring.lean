module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Mo, "The structure of simply colored
   coalgebras", arXiv:2301.08462, https://arxiv.org/abs/2301.08462. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08462.Coloring

/-!
# Bigraded Coloring of Coalgebra Retractions and Simply Colored Coalgebras

Second half of Section 2.2.3 ("How is simply colored coalgebra 'colored'?",
`main.tex` L645–668) of Yang Mo, *The structure of simply colored
coalgebras* (`arXiv:2301.08462`), formalized over an arbitrary commutative ring `R`.

## Source correspondence

- `main.tex` (Section 2.2.3, `arXiv:2301.08462`):
  - Prop (L646–L661) & Summary (L663–L667): `CoalgebraRetraction.{piece, coidealPiece,
    isInternal_piece, comul_mem_iSup_piece, isInternal_coideal_piece, coidealPiece_eq_piece_of_ne,
    piece_diag_eq_sup, disjoint_span_ι_single_coidealPiece, comul_sub_left_mem_coideal_tensor,
    comul_sub_right_mem_tensor_coideal, reducedComul_of_mem_piece,
    reducedComul_mem_iSup_coidealPiece, coidealReducedComul_mem_iSup_piece}` and
    `SimplyColoredCoalgebra` wrappers.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08462

open scoped TensorProduct DirectSum
open WithConv

universe u v w

/-! ### Proposition (L646–L661) and Summary (L663–L667): Coloring of Coalgebra Retractions -/

section RetractionColoring

variable {R : Type u} {C : Type v} {G : Type w}
variable [CommRing R] [AddCommGroup C] [Module R C] [Coalgebra R C]

namespace CoalgebraRetraction

variable (r : CoalgebraRetraction R C (G →₀ R))

/-- The `(g', g)`-colored component `^{g'} C^g` of `C` for a coalgebra retraction onto `C[G]`
(`main.tex` L649). -/
noncomputable def piece (g' g : G) : Submodule R C where
  carrier := {x : C |
    r.leftCoact x = Finsupp.single g' (1 : R) ⊗ₜ[R] x ∧
      r.rightCoact x = x ⊗ₜ[R] Finsupp.single g (1 : R)}
  add_mem' {a b} ha hb := ⟨by rw [map_add, ha.1, hb.1, TensorProduct.tmul_add],
    by rw [map_add, ha.2, hb.2, TensorProduct.add_tmul]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' a {x} hx := ⟨by rw [map_smul, hx.1, TensorProduct.tmul_smul],
    by rw [map_smul, hx.2, TensorProduct.smul_tmul']⟩

/-- The `(g', g)`-colored coideal component `^{g'} I^g = ^{g'} C^g ∩ I` (`main.tex` L650, L665). -/
noncomputable def coidealPiece (g' g : G) : Submodule R C := r.piece g' g ⊓ r.coideal

theorem coidealPiece_def (g' g : G) : r.coidealPiece g' g = r.piece g' g ⊓ r.coideal := (rfl)
@[simp] theorem mem_piece_iff {g' g : G} {x : C} :
    x ∈ r.piece g' g ↔
      r.leftCoact x = Finsupp.single g' (1 : R) ⊗ₜ[R] x ∧
        r.rightCoact x = x ⊗ₜ[R] Finsupp.single g (1 : R) := Iff.rfl
@[simp] theorem mem_coidealPiece_iff {g' g : G} {x : C} :
    x ∈ r.coidealPiece g' g ↔ x ∈ r.piece g' g ∧ r.δ x = 0 := by
  rw [coidealPiece_def, Submodule.mem_inf, r.mem_coideal_iff]

private lemma comul_δ (c : C) :
    Coalgebra.comul (R := R) (r.δ c) =
      TensorProduct.map r.δ.toLinearMap r.δ.toLinearMap (Coalgebra.comul (R := R) c) :=
  (LinearMap.congr_fun r.δ.map_comp_comul c).symm

private lemma leftProj_dualBasis_eq_rightCoact (g : G) (c : C) :
    leftProj (r.dualBasis g) c =
      LinearMap.tensorComponent (setLikeDualBasis R G g).ofConv (r.rightCoact c) := by
  rw [leftProj_apply, r.rightCoact_def, LinearMap.comp_apply]
  have h : LinearMap.tensorComponent (r.dualBasis g).ofConv =
      LinearMap.tensorComponent (setLikeDualBasis R G g).ofConv ∘ₗ r.δ.toLinearMap.lTensor C :=
    TensorProduct.ext' fun _ _ ↦ by simp
  exact LinearMap.congr_fun h (Coalgebra.comul (R := R) c)

private lemma rightProj_dualBasis_eq_leftCoact (g' : G) (c : C) :
    rightProj (r.dualBasis g') c =
      TensorProduct.lid R C ((setLikeDualBasis R G g').ofConv.rTensor C (r.leftCoact c)) := by
  rw [rightProj_apply, r.leftCoact_def, LinearMap.comp_apply]
  have h : (r.dualBasis g').ofConv.rTensor C =
      (setLikeDualBasis R G g').ofConv.rTensor C ∘ₗ r.δ.toLinearMap.rTensor C :=
    TensorProduct.ext' fun _ _ ↦ by simp
  exact congrArg (TensorProduct.lid R C) (LinearMap.congr_fun h (Coalgebra.comul (R := R) c))

private lemma δ_leftProj_dualBasis (g : G) (c : C) :
    r.δ (leftProj (r.dualBasis g) c) = (r.dualBasis g).ofConv c • Finsupp.single g (1 : R) := by
  have hδ : r.δ (leftProj (r.dualBasis g) c) = leftProj (setLikeDualBasis R G g) (r.δ c) := by
    rw [leftProj_apply, leftProj_apply, r.comul_δ]
    have h : r.δ.toLinearMap ∘ₗ LinearMap.tensorComponent (r.dualBasis g).ofConv =
        LinearMap.tensorComponent (setLikeDualBasis R G g).ofConv ∘ₗ
          TensorProduct.map r.δ.toLinearMap r.δ.toLinearMap :=
      TensorProduct.ext' fun _ _ ↦ by simp
    exact LinearMap.congr_fun h (Coalgebra.comul (R := R) c)
  rw [hδ, leftProj_setLikeDualBasis_apply, r.dualBasis_apply]

private lemma δ_rightProj_dualBasis (g' : G) (c : C) :
    r.δ (rightProj (r.dualBasis g') c) = (r.dualBasis g').ofConv c • Finsupp.single g' (1 : R) := by
  have hδ : r.δ (rightProj (r.dualBasis g') c) = rightProj (setLikeDualBasis R G g') (r.δ c) := by
    rw [rightProj_apply, rightProj_apply, r.comul_δ]
    have h : r.δ.toLinearMap ∘ₗ (TensorProduct.lid R C).toLinearMap ∘ₗ
          (r.dualBasis g').ofConv.rTensor C =
        (TensorProduct.lid R (G →₀ R)).toLinearMap ∘ₗ
          (setLikeDualBasis R G g').ofConv.rTensor (G →₀ R) ∘ₗ
            TensorProduct.map r.δ.toLinearMap r.δ.toLinearMap :=
      TensorProduct.ext' fun _ _ ↦ by simp
    exact LinearMap.congr_fun h (Coalgebra.comul (R := R) c)
  rw [hδ, rightProj_setLikeDualBasis_apply, r.dualBasis_apply]

private lemma leftProj_rightProj_dualBasis_mem_piece (g' g : G) (c : C) :
    leftProj (r.dualBasis g) (rightProj (r.dualBasis g') c) ∈ r.piece g' g := by
  rw [r.mem_piece_iff]; refine ⟨?_, ?_⟩
  · have hcomm : leftProj (r.dualBasis g) (rightProj (r.dualBasis g') c) =
        rightProj (r.dualBasis g') (leftProj (r.dualBasis g) c) :=
      LinearMap.congr_fun (leftProj_comp_rightProj _ _) c
    have hR := LinearMap.congr_fun (rTensor_rightProj_comp_comul (r.dualBasis g'))
      (leftProj (r.dualBasis g) c)
    simp only [LinearMap.comp_apply] at hR
    rw [hcomm, r.leftCoact_def, LinearMap.comp_apply, ← hR,
      ← LinearMap.comp_apply (f := r.δ.toLinearMap.rTensor C), ← LinearMap.rTensor_comp]
    have hcomp : (r.δ.toLinearMap ∘ₗ rightProj (r.dualBasis g')).rTensor C =
        TensorProduct.mk R (G →₀ R) C (Finsupp.single g' (1 : R)) ∘ₗ
          (TensorProduct.lid R C).toLinearMap ∘ₗ (r.dualBasis g').ofConv.rTensor C :=
      TensorProduct.ext' fun a b ↦ by
        simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
          TensorProduct.lid_tmul, TensorProduct.mk_apply]
        change r.δ (rightProj (r.dualBasis g') a) ⊗ₜ[R] b = _
        rw [r.δ_rightProj_dualBasis, TensorProduct.smul_tmul]
    rw [hcomp, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← rightProj_apply]; rfl
  · have hL := LinearMap.congr_fun (lTensor_leftProj_comp_comul (r.dualBasis g))
      (rightProj (r.dualBasis g') c)
    simp only [LinearMap.comp_apply] at hL
    rw [r.rightCoact_def, LinearMap.comp_apply, ← hL,
      ← LinearMap.comp_apply (f := r.δ.toLinearMap.lTensor C), ← LinearMap.lTensor_comp]
    have hcomp : (r.δ.toLinearMap ∘ₗ leftProj (r.dualBasis g)).lTensor C =
        (TensorProduct.mk R C (G →₀ R)).flip (Finsupp.single g (1 : R)) ∘ₗ
          LinearMap.tensorComponent (r.dualBasis g).ofConv :=
      TensorProduct.ext' fun a b ↦ by
        simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.tensorComponent_tmul,
          LinearMap.flip_apply, TensorProduct.mk_apply]
        change a ⊗ₜ[R] r.δ (leftProj (r.dualBasis g) b) = _
        rw [r.δ_leftProj_dualBasis, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [hcomp, LinearMap.comp_apply, ← leftProj_apply]; rfl

theorem leftProj_dualBasis_of_mem_piece {g' g : G} {x : C} (hx : x ∈ r.piece g' g) :
    leftProj (r.dualBasis g) x = x := by
  rw [r.leftProj_dualBasis_eq_rightCoact, (r.mem_piece_iff.mp hx).2]; simp

theorem rightProj_dualBasis_of_mem_piece {g' g : G} {x : C} (hx : x ∈ r.piece g' g) :
    rightProj (r.dualBasis g') x = x := by
  rw [r.rightProj_dualBasis_eq_leftCoact, (r.mem_piece_iff.mp hx).1]; simp

private lemma leftProj_rightProj_dualBasis_of_mem_piece [DecidableEq G] {p q : G × G} {x : C}
    (hx : x ∈ r.piece p.1 p.2) :
    leftProj (r.dualBasis q.2) (rightProj (r.dualBasis q.1) x) = if p = q then x else 0 := by
  rw [r.rightProj_dualBasis_eq_leftCoact, (r.mem_piece_iff.mp hx).1]
  simp only [LinearMap.rTensor_tmul, setLikeDualBasis_apply, TensorProduct.lid_tmul]
  by_cases h1 : p.1 = q.1
  · rw [h1, Finsupp.single_eq_same, one_smul, r.leftProj_dualBasis_eq_rightCoact,
      (r.mem_piece_iff.mp hx).2, LinearMap.tensorComponent_tmul, setLikeDualBasis_apply]
    by_cases h2 : p.2 = q.2
    · have hpq : p = q := Prod.ext h1 h2; rw [h2]; simp [hpq]
    · have hpq : p ≠ q := fun h ↦ h2 (congrArg Prod.snd h)
      simp [Finsupp.single_eq_of_ne (Ne.symm h2), hpq]
  · have hpq : p ≠ q := fun h ↦ h1 (congrArg Prod.fst h)
    simp [Finsupp.single_eq_of_ne (Ne.symm h1), hpq]

theorem piece_eq_range (g' g : G) :
    r.piece g' g = LinearMap.range (leftProj (r.dualBasis g) ∘ₗ rightProj (r.dualBasis g')) := by
  ext x
  refine ⟨fun hx ↦ ⟨x, ?_⟩, fun ⟨c, hc⟩ ↦ hc ▸ r.leftProj_rightProj_dualBasis_mem_piece g' g c⟩
  rw [LinearMap.comp_apply, r.rightProj_dualBasis_of_mem_piece hx,
    r.leftProj_dualBasis_of_mem_piece hx]

private lemma support_and_finsum_pieceProj (c : C) :
    (Function.support fun p : G × G ↦
        leftProj (r.dualBasis p.2) (rightProj (r.dualBasis p.1) c)).Finite ∧
      ∑ᶠ p : G × G, leftProj (r.dualBasis p.2) (rightProj (r.dualBasis p.1) c) = c :=
  have he := r.isOrthonormalIdempotentFamily_dualBasis
  finsum_comp_prod (fun g' ↦ rightProj (r.dualBasis g')) (fun g ↦ leftProj (r.dualBasis g))
    he.support_rightProj_finite he.finsum_rightProj
    he.support_leftProj_finite he.finsum_leftProj c

/-- `C` decomposes as the internal direct sum `C = ⨁_{g', g ∈ G} ^{g'} C^g` (`main.tex` L665). -/
theorem isInternal_piece [DecidableEq G] :
    DirectSum.IsInternal (fun p : G × G ↦ r.piece p.1 p.2) :=
  isInternal_of_proj (fun p : G × G ↦ leftProj (r.dualBasis p.2) ∘ₗ rightProj (r.dualBasis p.1))
    (fun p c ↦ r.leftProj_rightProj_dualBasis_mem_piece p.1 p.2 c)
    (fun _ _ _ hx ↦ r.leftProj_rightProj_dualBasis_of_mem_piece hx)
    (fun c ↦ (r.support_and_finsum_pieceProj c).1)
    (fun c ↦ (r.support_and_finsum_pieceProj c).2)

/-- **Proposition (L646) part (1)** (`main.tex` L649):
`Δ(^{g'} C^g) ⊆ ∑_{s ∈ G} ^{g'} C^s ⊗ ^s C^g`. -/
theorem comul_mem_iSup_piece {g' g : G} {x : C} (hx : x ∈ r.piece g' g) :
    Coalgebra.comul (R := R) x ∈
      ⨆ s : G,
        LinearMap.range (TensorProduct.map (r.piece g' s).subtype (r.piece s g).subtype) := by
  have he := r.isOrthonormalIdempotentFamily_dualBasis
  have hfin := he.support_map_leftProj_rightProj_comul_finite x
  rw [← he.finsum_map_leftProj_rightProj_comul x, finsum_eq_sum _ hfin]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  have hx_eq : Coalgebra.comul (R := R) x =
      TensorProduct.map (rightProj (r.dualBasis g')) (leftProj (r.dualBasis g))
        (Coalgebra.comul (R := R) x) := by
    have hL := LinearMap.congr_fun (lTensor_leftProj_comp_comul (r.dualBasis g)) x
    have hR := LinearMap.congr_fun (rTensor_rightProj_comp_comul (r.dualBasis g')) x
    simp only [LinearMap.comp_apply, r.leftProj_dualBasis_of_mem_piece hx,
      r.rightProj_dualBasis_of_mem_piece hx] at hL hR
    rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hL, hR]
  rw [hx_eq, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
  let fL : C →ₗ[R] r.piece g' s :=
    (leftProj (r.dualBasis s) ∘ₗ rightProj (r.dualBasis g')).codRestrict _ fun c ↦
      r.leftProj_rightProj_dualBasis_mem_piece g' s c
  let fR : C →ₗ[R] r.piece s g :=
    (rightProj (r.dualBasis s) ∘ₗ leftProj (r.dualBasis g)).codRestrict _ fun c ↦ by
      rw [LinearMap.comp_apply, ← LinearMap.comp_apply (f := rightProj (r.dualBasis s)),
        ← leftProj_comp_rightProj]
      exact r.leftProj_rightProj_dualBasis_mem_piece s g c
  refine Submodule.mem_iSup_of_mem s ⟨TensorProduct.map fL fR (Coalgebra.comul (R := R) x), ?_⟩
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]; rfl

theorem ι_single_mem_piece (g : G) : r.ι (Finsupp.single g (1 : R)) ∈ r.piece g g := by
  have hcomul : Coalgebra.comul (R := R) (r.ι (Finsupp.single g (1 : R))) =
      r.ι (Finsupp.single g (1 : R)) ⊗ₜ[R] r.ι (Finsupp.single g (1 : R)) := by
    have h := LinearMap.congr_fun r.ι.map_comp_comul (Finsupp.single g (1 : R))
    simp only [LinearMap.comp_apply,
      (Finsupp.isGroupLikeElem_single_one R g).comul_eq_tmul_self, TensorProduct.map_tmul] at h
    exact h.symm
  refine ⟨?_, ?_⟩
  · rw [r.leftCoact_def, LinearMap.comp_apply, hcomul, LinearMap.rTensor_tmul]
    change r.δ (r.ι (Finsupp.single g 1)) ⊗ₜ[R] r.ι (Finsupp.single g 1) = _; rw [r.δ_ι]
  · rw [r.rightCoact_def, LinearMap.comp_apply, hcomul, LinearMap.lTensor_tmul]
    change r.ι (Finsupp.single g 1) ⊗ₜ[R] r.δ (r.ι (Finsupp.single g 1)) = _; rw [r.δ_ι]

theorem δ_apply_eq_zero_of_mem_piece_left {g' g s : G} {x : C} (hx : x ∈ r.piece g' g)
    (hs : s ≠ g') : r.δ x s = 0 := by
  have hcomul : Coalgebra.comul (R := R) (r.δ x) = Finsupp.single g' (1 : R) ⊗ₜ[R] r.δ x := by
    rw [r.comul_δ, ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply]
    have hl : r.δ.toLinearMap.rTensor C (Coalgebra.comul (R := R) x) = r.leftCoact x := by
      rw [r.leftCoact_def, LinearMap.comp_apply]
    rw [hl, (r.mem_piece_iff.mp hx).1, LinearMap.lTensor_tmul]; rfl
  have hproj : r.δ x s • Finsupp.single s (1 : R) = 0 := by
    rw [← rightProj_setLikeDualBasis_apply, rightProj_apply, hcomul, LinearMap.rTensor_tmul,
      setLikeDualBasis_apply, Finsupp.single_eq_of_ne hs, TensorProduct.zero_tmul, map_zero]
  simpa using congrArg (fun f : G →₀ R ↦ f s) hproj

theorem δ_apply_eq_zero_of_mem_piece_right {g' g s : G} {x : C} (hx : x ∈ r.piece g' g)
    (hs : s ≠ g) : r.δ x s = 0 := by
  have hcomul : Coalgebra.comul (R := R) (r.δ x) = r.δ x ⊗ₜ[R] Finsupp.single g (1 : R) := by
    rw [r.comul_δ, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
    have hr : r.δ.toLinearMap.lTensor C (Coalgebra.comul (R := R) x) = r.rightCoact x := by
      rw [r.rightCoact_def, LinearMap.comp_apply]
    rw [hr, (r.mem_piece_iff.mp hx).2, LinearMap.rTensor_tmul]; rfl
  have hproj : r.δ x s • Finsupp.single s (1 : R) = 0 := by
    rw [← leftProj_setLikeDualBasis_apply, leftProj_apply, hcomul, LinearMap.tensorComponent_tmul,
      setLikeDualBasis_apply, Finsupp.single_eq_of_ne hs, zero_smul]
  simpa using congrArg (fun f : G →₀ R ↦ f s) hproj

/-- **Proposition (L646) part (2b)** (`main.tex` L650): for `g' ≠ g`, `^{g'} C^g ≤ I = ker δ`. -/
theorem δ_eq_zero_of_mem_piece_of_ne {g' g : G} (hne : g' ≠ g) {x : C} (hx : x ∈ r.piece g' g) :
    r.δ x = 0 := by
  ext s; by_cases hs : s = g'
  · subst hs; exact r.δ_apply_eq_zero_of_mem_piece_right hx hne
  · exact r.δ_apply_eq_zero_of_mem_piece_left hx hs

theorem piece_le_coideal_of_ne {g' g : G} (hne : g' ≠ g) : r.piece g' g ≤ r.coideal :=
  fun _ hx ↦ r.mem_coideal_iff.mpr (r.δ_eq_zero_of_mem_piece_of_ne hne hx)

theorem coidealPiece_eq_piece_of_ne {g' g : G} (hne : g' ≠ g) :
    r.coidealPiece g' g = r.piece g' g := inf_eq_left.mpr (r.piece_le_coideal_of_ne hne)

theorem counit_eq_zero_of_mem_piece_of_ne {g' g : G} (hne : g' ≠ g) {x : C}
    (hx : x ∈ r.piece g' g) : Coalgebra.counit (R := R) x = 0 := by
  rw [← CoalgHomClass.counit_comp_apply r.δ x, r.δ_eq_zero_of_mem_piece_of_ne hne hx, map_zero]

theorem δ_of_mem_piece_self {g : G} {x : C} (hx : x ∈ r.piece g g) :
    r.δ x = Finsupp.single g (Coalgebra.counit (R := R) x) := by
  have hsingle : r.δ x = Finsupp.single g (r.δ x g) := by
    ext s; by_cases hs : s = g
    · subst hs; simp
    · rw [r.δ_apply_eq_zero_of_mem_piece_left hx hs, Finsupp.single_eq_of_ne hs]
  have hε := CoalgHomClass.counit_comp_apply r.δ x
  rw [hsingle, Finsupp.counit_single, CommSemiring.counit_apply] at hε
  rw [hsingle, hε]

private lemma ι_δ_of_mem_piece_self {g : G} {x : C} (hx : x ∈ r.piece g g) :
    r.ι (r.δ x) = Coalgebra.counit (R := R) x • r.ι (Finsupp.single g (1 : R)) := by
  rw [r.δ_of_mem_piece_self hx]
  conv_lhs => rw [← mul_one (Coalgebra.counit (R := R) x), ← smul_eq_mul, ← Finsupp.smul_single]
  exact map_smul r.ι _ _

/-- **Summary (L665)**: `^g C^g = R · ι(single g 1) ⊔ ^g I^g`. -/
theorem piece_diag_eq_sup (g : G) :
    r.piece g g = Submodule.span R {r.ι (Finsupp.single g (1 : R))} ⊔ r.coidealPiece g g := by
  apply le_antisymm _
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (r.ι_single_mem_piece g)) inf_le_left)
  intro x hx
  have hsplit : x = Coalgebra.counit (R := R) x • r.ι (Finsupp.single g (1 : R)) +
      r.coidealProjEnd x := by
    rw [r.coidealProjEnd_apply, r.ι_δ_of_mem_piece_self hx, add_sub_cancel]
  rw [hsplit]
  refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    ⟨?_, r.coidealProjEnd_mem_coideal x⟩
  rw [r.coidealProjEnd_apply, r.ι_δ_of_mem_piece_self hx]
  exact (r.piece g g).sub_mem hx ((r.piece g g).smul_mem _ (r.ι_single_mem_piece g))

/-- **Summary (L665)**: `R · ι(single g 1)` and `^g I^g` are disjoint, so
`^g C^g = R · ι(single g 1) ⊕ ^g I^g`. -/
theorem disjoint_span_ι_single_coidealPiece (g : G) :
    Disjoint (Submodule.span R {r.ι (Finsupp.single g (1 : R))}) (r.coidealPiece g g) := by
  rw [Submodule.disjoint_def]; intro x hx₁ hx₂
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
  have h0 : r.δ (a • r.ι (Finsupp.single g (1 : R))) = 0 := (r.mem_coidealPiece_iff.mp hx₂).2
  rw [map_smul, r.δ_ι] at h0
  have ha : a = 0 := by simpa using congrArg (fun f : G →₀ R ↦ f g) h0
  rw [ha, zero_smul]

theorem coidealProjEnd_mem_coidealPiece {g' g : G} {x : C} (hx : x ∈ r.piece g' g) :
    r.coidealProjEnd x ∈ r.coidealPiece g' g := by
  refine ⟨?_, r.coidealProjEnd_mem_coideal x⟩
  by_cases h : g' = g
  · subst h; rw [coidealProjEnd_apply, r.ι_δ_of_mem_piece_self hx]
    exact (r.piece g' g').sub_mem hx ((r.piece g' g').smul_mem _ (r.ι_single_mem_piece g'))
  · rw [r.coidealProjEnd_eq_self_of_mem (r.piece_le_coideal_of_ne h hx)]; exact hx

/-- **Proposition (L646) part (2a)** (`main.tex` L650): `I = ⨁_{g', g ∈ G} (^{g'} C^g ∩ I)` as an
internal direct sum on `r.coideal`. -/
theorem isInternal_coideal_piece [DecidableEq G] :
    DirectSum.IsInternal (fun p : G × G ↦ (r.piece p.1 p.2).comap r.coideal.subtype) := by
  let P : G × G → r.coideal →ₗ[R] r.coideal := fun p ↦
    r.coidealProj ∘ₗ leftProj (r.dualBasis p.2) ∘ₗ rightProj (r.dualBasis p.1) ∘ₗ r.coideal.subtype
  refine isInternal_of_proj P ?_ ?_ ?_ ?_
  · intro p ⟨y, _⟩
    rw [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, r.coe_coidealProj_apply, ← r.coidealProjEnd_apply]
    exact (r.coidealProjEnd_mem_coidealPiece (r.leftProj_rightProj_dualBasis_mem_piece p.1 p.2 y)).1
  · intro p q ⟨y, hy⟩ hmem
    have hy' : y ∈ r.piece p.1 p.2 := hmem
    apply Subtype.ext
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      r.coe_coidealProj_apply, ← r.coidealProjEnd_apply,
      r.leftProj_rightProj_dualBasis_of_mem_piece hy']
    split_ifs <;> simp [r.coidealProjEnd_eq_self_of_mem hy]
  · intro ⟨y, _⟩
    refine (r.support_and_finsum_pieceProj y).1.subset fun p hp h0 ↦ hp ?_
    change r.coidealProj (leftProj (r.dualBasis p.2) (rightProj (r.dualBasis p.1) y)) = 0
    rw [show leftProj (r.dualBasis p.2) (rightProj (r.dualBasis p.1) y) = 0 from h0, map_zero]
  · intro ⟨y, hy⟩
    have hfin := (r.support_and_finsum_pieceProj y).1
    have hsub : (Function.support fun p : G × G ↦ P p ⟨y, hy⟩) ⊆ (hfin.toFinset : Set (G × G)) :=
      fun p hp ↦ by
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]; intro h0; exact hp (by
          change r.coidealProj (leftProj (r.dualBasis p.2) (rightProj (r.dualBasis p.1) y)) = 0
          have hzero : leftProj (r.dualBasis p.2) (rightProj (r.dualBasis p.1) y) = 0 := h0
          rw [hzero, map_zero])
    rw [finsum_eq_sum_of_support_subset _ hsub]
    change ∑ p ∈ hfin.toFinset,
        r.coidealProj (leftProj (r.dualBasis p.2) (rightProj (r.dualBasis p.1) y)) = ⟨y, hy⟩
    rw [← map_sum, ← finsum_eq_sum _ hfin, (r.support_and_finsum_pieceProj y).2]
    apply Subtype.ext; rw [r.coe_coidealProj_apply, r.mem_coideal_iff.mp hy, map_zero, sub_zero]

/-- In `C`, the submodules `^{g'} I^g` span `I = r.coideal` (`main.tex` L650). -/
theorem iSup_coidealPiece_eq_coideal :
    (⨆ p : G × G, r.coidealPiece p.1 p.2) = r.coideal := by
  classical
  apply le_antisymm (iSup_le fun _ ↦ inf_le_right)
  intro y hy
  have hmem : (⟨y, hy⟩ : r.coideal) ∈ ⨆ p : G × G, (r.piece p.1 p.2).comap r.coideal.subtype := by
    rw [DirectSum.IsInternal.submodule_iSup_eq_top r.isInternal_coideal_piece]; trivial
  have hmap := Submodule.mem_map_of_mem (f := r.coideal.subtype) hmem
  rw [Submodule.map_iSup] at hmap
  have hle : ∀ p : G × G,
      Submodule.map r.coideal.subtype ((r.piece p.1 p.2).comap r.coideal.subtype) ≤
        r.coidealPiece p.1 p.2 := fun _ _ ⟨⟨_, hz⟩, hzp, hEq⟩ ↦ hEq ▸ ⟨hzp, hz⟩
  exact iSup_mono hle hmap

theorem iSupIndep_coidealPiece :
    iSupIndep (fun p : G × G ↦ r.coidealPiece p.1 p.2) := by
  classical
  exact (DirectSum.IsInternal.submodule_iSupIndep r.isInternal_piece).mono fun _ ↦ inf_le_left

private lemma rTensor_idem_comul_of_mem_piece {g' g : G} {x : C} (hx : x ∈ r.piece g' g) :
    r.idem.toLinearMap.rTensor C (Coalgebra.comul (R := R) x) =
      r.ι (Finsupp.single g' (1 : R)) ⊗ₜ[R] x := by
  rw [show r.idem.toLinearMap = r.ι.toLinearMap ∘ₗ r.δ.toLinearMap from
      LinearMap.ext fun c ↦ r.idem_apply c, LinearMap.rTensor_comp, LinearMap.comp_apply]
  have hl : r.δ.toLinearMap.rTensor C (Coalgebra.comul (R := R) x) = r.leftCoact x := by
    rw [r.leftCoact_def, LinearMap.comp_apply]
  rw [hl, (r.mem_piece_iff.mp hx).1, LinearMap.rTensor_tmul]; rfl

private lemma lTensor_idem_comul_of_mem_piece {g' g : G} {x : C} (hx : x ∈ r.piece g' g) :
    r.idem.toLinearMap.lTensor C (Coalgebra.comul (R := R) x) =
      x ⊗ₜ[R] r.ι (Finsupp.single g (1 : R)) := by
  rw [show r.idem.toLinearMap = r.ι.toLinearMap ∘ₗ r.δ.toLinearMap from
      LinearMap.ext fun c ↦ r.idem_apply c, LinearMap.lTensor_comp, LinearMap.comp_apply]
  have hr : r.δ.toLinearMap.lTensor C (Coalgebra.comul (R := R) x) = r.rightCoact x := by
    rw [r.rightCoact_def, LinearMap.comp_apply]
  rw [hr, (r.mem_piece_iff.mp hx).2, LinearMap.lTensor_tmul]; rfl

/-- **Proposition (L646) part (3a)** (`main.tex` L651): for `x ∈ ^{g'} C^g`,
`Δ(x) - ι(single g' 1) ⊗ x ∈ I ⊗ C`. -/
theorem comul_sub_left_mem_coideal_tensor {g' g : G} {x : C} (hx : x ∈ r.piece g' g) :
    Coalgebra.comul (R := R) x - r.ι (Finsupp.single g' (1 : R)) ⊗ₜ[R] x ∈
      LinearMap.range (r.coideal.subtype.rTensor C) := by
  refine ⟨r.coidealProj.rTensor C (Coalgebra.comul (R := R) x), ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, r.subtype_comp_coidealProj,
    r.coidealProjEnd_def, LinearMap.rTensor_sub, LinearMap.rTensor_id, LinearMap.sub_apply,
    LinearMap.id_apply, r.rTensor_idem_comul_of_mem_piece hx]

/-- **Proposition (L646) part (3b)** (`main.tex` L651): for `x ∈ ^{g'} C^g`,
`Δ(x) - x ⊗ ι(single g 1) ∈ C ⊗ I`. -/
theorem comul_sub_right_mem_tensor_coideal {g' g : G} {x : C} (hx : x ∈ r.piece g' g) :
    Coalgebra.comul (R := R) x - x ⊗ₜ[R] r.ι (Finsupp.single g (1 : R)) ∈
      LinearMap.range (r.coideal.subtype.lTensor C) := by
  refine ⟨r.coidealProj.lTensor C (Coalgebra.comul (R := R) x), ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, r.subtype_comp_coidealProj,
    r.coidealProjEnd_def, LinearMap.lTensor_sub, LinearMap.lTensor_id, LinearMap.sub_apply,
    LinearMap.id_apply, r.lTensor_idem_comul_of_mem_piece hx]

/-- **Summary (L666)**: for `x ∈ ^{g'} C^g`,
`Δ̄(x) = Δ(x) - x ⊗ ι(single g 1) - ι(single g' 1) ⊗ x`. -/
theorem reducedComul_of_mem_piece {g' g : G} {x : C} (hx : x ∈ r.piece g' g) :
    r.reducedComul x =
      Coalgebra.comul (R := R) x - x ⊗ₜ[R] r.ι (Finsupp.single g (1 : R)) -
        r.ι (Finsupp.single g' (1 : R)) ⊗ₜ[R] x := by
  rw [r.reducedComul_apply, r.lTensor_idem_comul_of_mem_piece hx,
    r.rTensor_idem_comul_of_mem_piece hx]

/-- **Summary (L666)**: for `x ∈ ^{g'} I^g`,
`Δ̄(x) ∈ ∑_{s ∈ G} ^{g'} I^s ⊗ ^s I^g` inside `C ⊗ C`. -/
theorem reducedComul_mem_iSup_coidealPiece {g' g : G} {x : C} (hx : x ∈ r.coidealPiece g' g) :
    r.reducedComul x ∈
      ⨆ s : G, LinearMap.range
        (TensorProduct.map (r.coidealPiece g' s).subtype (r.coidealPiece s g).subtype) := by
  rw [r.reducedComul_eq_map_coidealProjEnd hx.2]
  refine Submodule.iSup_induction (motive := fun t ↦
      TensorProduct.map r.coidealProjEnd r.coidealProjEnd t ∈
        ⨆ s : G, LinearMap.range
          (TensorProduct.map (r.coidealPiece g' s).subtype (r.coidealPiece s g).subtype))
    _ (r.comul_mem_iSup_piece hx.1) (fun s _ ⟨u, hu⟩ ↦ ?_) (by simp)
    (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
  subst hu
  let fL : r.piece g' s →ₗ[R] r.coidealPiece g' s :=
    (r.coidealProjEnd ∘ₗ (r.piece g' s).subtype).codRestrict _ fun a ↦
      r.coidealProjEnd_mem_coidealPiece a.2
  let fR : r.piece s g →ₗ[R] r.coidealPiece s g :=
    (r.coidealProjEnd ∘ₗ (r.piece s g).subtype).codRestrict _ fun b ↦
      r.coidealProjEnd_mem_coidealPiece b.2
  refine Submodule.mem_iSup_of_mem s ⟨TensorProduct.map fL fR u, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    ← TensorProduct.map_comp]; rfl

/-- Intrinsic coideal version of the bigraded reduced comultiplication (`main.tex` L666, L694):
for `x : r.coideal` in the `(g', g)`-piece, `(π_I ⊗ π_I)(Δ x)` lies in
`⨆ s, (^{g'} I^s) ⊗ (^s I^g)` inside `r.coideal ⊗ r.coideal`. -/
theorem coidealReducedComul_mem_iSup_piece {g' g : G} {x : r.coideal}
    (hx : (x : C) ∈ r.piece g' g) :
    TensorProduct.map r.coidealProj r.coidealProj (Coalgebra.comul (R := R) (x : C)) ∈
      ⨆ s : G, LinearMap.range (TensorProduct.map
        ((r.piece g' s).comap r.coideal.subtype).subtype
        ((r.piece s g).comap r.coideal.subtype).subtype) := by
  refine Submodule.iSup_induction (motive := fun t ↦
      TensorProduct.map r.coidealProj r.coidealProj t ∈
        ⨆ s : G, LinearMap.range (TensorProduct.map
          ((r.piece g' s).comap r.coideal.subtype).subtype
          ((r.piece s g).comap r.coideal.subtype).subtype))
    _ (r.comul_mem_iSup_piece hx) (fun s _ ⟨u, hu⟩ ↦ ?_) (by simp)
    (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
  subst hu
  let mkF (a b : G) : r.piece a b →ₗ[R] (r.piece a b).comap r.coideal.subtype :=
    (r.coidealProj ∘ₗ (r.piece a b).subtype).codRestrict _ fun z ↦ by
      rw [Submodule.mem_comap, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.coe_subtype,
        r.coe_coidealProj_apply, ← r.coidealProjEnd_apply]
      exact (r.coidealProjEnd_mem_coidealPiece z.2).1
  refine Submodule.mem_iSup_of_mem s ⟨TensorProduct.map (mkF g' s) (mkF s g) u, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    ← TensorProduct.map_comp]; rfl

end CoalgebraRetraction

/-! #### Specializations to `SimplyColoredCoalgebra` (`main.tex` L663–L667) -/

namespace SimplyColoredCoalgebra

variable (sc : SimplyColoredCoalgebra R C G)

/-- The `(g', g)`-colored component `^{g'} C^g` of a simply colored coalgebra (`main.tex` L665). -/
noncomputable def piece (g' g : G) : Submodule R C := sc.toRetraction.piece g' g
/-- The `(g', g)`-colored coideal component `^{g'} I^g = ^{g'} C^g ∩ I` (`main.tex` L665). -/
noncomputable def coidealPiece (g' g : G) : Submodule R C := sc.toRetraction.coidealPiece g' g
theorem piece_def (g' g : G) : sc.piece g' g = sc.toRetraction.piece g' g := (rfl)
theorem coidealPiece_def (g' g : G) : sc.coidealPiece g' g = sc.piece g' g ⊓ sc.coideal := by
  have hco : sc.toRetraction.coideal = sc.coideal := by
    rw [sc.toRetraction.coideal_def, sc.coideal_def, sc.toRetraction_δ]
  rw [coidealPiece, CoalgebraRetraction.coidealPiece_def, hco]; rfl
theorem isInternal_piece [DecidableEq G] :
    DirectSum.IsInternal (fun p : G × G ↦ sc.piece p.1 p.2) := sc.toRetraction.isInternal_piece
theorem isInternal_coideal_piece [DecidableEq G] :
    DirectSum.IsInternal
      (fun p : G × G ↦ (sc.piece p.1 p.2).comap sc.toRetraction.coideal.subtype) :=
  sc.toRetraction.isInternal_coideal_piece
theorem coidealPiece_eq_piece_of_ne {g' g : G} (hne : g' ≠ g) :
    sc.coidealPiece g' g = sc.piece g' g := sc.toRetraction.coidealPiece_eq_piece_of_ne hne
theorem piece_diag_eq_sup (g : G) :
    sc.piece g g = Submodule.span R {(sc.color g : C)} ⊔ sc.coidealPiece g g := by
  rw [piece, coidealPiece, sc.toRetraction.piece_diag_eq_sup g, sc.toRetraction_ι, sc.ι_single_one]
theorem disjoint_span_color_coidealPiece (g : G) :
    Disjoint (Submodule.span R {(sc.color g : C)}) (sc.coidealPiece g g) := by
  rw [coidealPiece, ← sc.ι_single_one g, ← sc.toRetraction_ι]
  exact sc.toRetraction.disjoint_span_ι_single_coidealPiece g
theorem comul_mem_iSup_piece {g' g : G} {x : C} (hx : x ∈ sc.piece g' g) :
    Coalgebra.comul (R := R) x ∈
      ⨆ s : G, LinearMap.range (TensorProduct.map (sc.piece g' s).subtype (sc.piece s g).subtype) :=
  sc.toRetraction.comul_mem_iSup_piece hx
theorem reducedComul_of_mem_piece {g' g : G} {x : C} (hx : x ∈ sc.piece g' g) :
    sc.toRetraction.reducedComul x =
      Coalgebra.comul (R := R) x - x ⊗ₜ[R] (sc.color g : C) - (sc.color g' : C) ⊗ₜ[R] x := by
  rw [sc.toRetraction.reducedComul_of_mem_piece hx, sc.toRetraction_ι, sc.ι_single_one,
    sc.ι_single_one]
theorem reducedComul_mem_iSup_coidealPiece {g' g : G} {x : C} (hx : x ∈ sc.coidealPiece g' g) :
    sc.toRetraction.reducedComul x ∈
      ⨆ s : G, LinearMap.range
        (TensorProduct.map (sc.coidealPiece g' s).subtype (sc.coidealPiece s g).subtype) :=
  sc.toRetraction.reducedComul_mem_iSup_coidealPiece hx
theorem exists_iterReducedComul_eq_zero {x : C} (hx : x ∈ sc.toRetraction.coideal) :
    ∃ n : ℕ, sc.toRetraction.iterReducedComul n x = 0 :=
  (CoalgebraRetraction.isConilpotent_def sc.toRetraction).mp sc.toRetraction_isConilpotent x hx

end SimplyColoredCoalgebra

end RetractionColoring

end Papers.arxiv_2301_08462
