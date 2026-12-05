module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangjun Zhu, Hong Wang, "Projective
   dimension and regularity of edge ideals of some vertex-weighted oriented unicyclic graphs",
   arXiv:2309.10317v1, https://arxiv.org/abs/2309.10317v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10317.UnicyclicTheorem

/-!
# General Vertex-Weighted Oriented Unicyclic Graphs (`thm:4` and `cor:3`)

This module proves the main results for possibly disconnected vertex-weighted oriented unicyclic
graphs in `main.tex`:

1. `disjointSum_fin_succ` and `disjointSum_fintype`: iterated disjoint-variable Künneth formulas
   (`lem:4`) over arbitrary nonempty finite families of homogeneous ideals.
2. `thm_4_isOrientedUnicyclic` (`thm:4`, `main.tex:1092-1098`; Intro Theorem 2,
   `main.tex:671-677`): exact `polyReg` and `polyPd` formulas via weakly connected component
   decomposition (`D.WCC`), combining `thm_3_isAttachedUnicyclic` on the unicyclic component and
   `lem_8_weightedRootedTree` on the rooted tree components.
3. `cor_3_depth_isOrientedUnicyclic` and `cor_3_depth_isOrientedUnicyclic_fintype` (`cor:3`,
   `main.tex:1115-1118`): `Ideal.depth (idealOfVars V k) (I(D)) = m` where `m` is the number of
   connected components, via the graded Auslander–Buchsbaum formula
   `TauCeti.polyPd_add_depth_eq_card`.

## Source correspondence (`main.tex`)

* Section 1 (Theorem 1.2, `main.tex:671-677`) and Section 3 (Theorem 3.5, `main.tex:1092-1098`):
  `thm_4_isOrientedUnicyclic`.
* Section 3 (Corollary 3.6, `main.tex:1115-1118`): `cor_3_depth_isOrientedUnicyclic`,
  `cor_3_depth_isOrientedUnicyclic_fintype`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2309_10317

universe u

/-! ### 1. Iterated disjoint-variable ideal sum (`lem:4` over finite families) -/

section IteratedDisjointSum

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private theorem polyReg_of_ideal_eq'' {V k : Type u} [Field k] [Finite V]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (h₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (heq : I₁ = I₂) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k I₁ h₁) =
      TauCeti.polyReg (TauCeti.ofIdealObj V k I₂ h₂) :=
  TauCeti.polyReg_of_iso (CategoryTheory.eqToIso (by subst heq; rfl))

private theorem polyPd_of_ideal_eq'' {V k : Type u} [Field k] [Finite V]
    {I₁ I₂ : Ideal (MvPolynomial V k)}
    (h₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (h₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (heq : I₁ = I₂) :
    TauCeti.polyPd (TauCeti.ofIdealObj V k I₁ h₁) =
      TauCeti.polyPd (TauCeti.ofIdealObj V k I₂ h₂) :=
  TauCeti.polyPd_of_iso (CategoryTheory.eqToIso (by subst heq; rfl))

private theorem isHomogeneous_iSup_map_rename {ι : Type*} {V : ι → Type u} {k : Type u} [Field k]
    {I : ∀ i : ι, Ideal (MvPolynomial (V i) k)}
    (hI : ∀ i : ι, (I i).IsHomogeneous (TauCeti.mvPolynomialGrade (V i) k)) :
    (⨆ i : ι, Ideal.map (MvPolynomial.rename (Sigma.mk i)).toRingHom (I i)).IsHomogeneous
      (TauCeti.mvPolynomialGrade (Σ i : ι, V i) k) :=
  Ideal.IsHomogeneous.iSup fun i ↦ TauCeti.isHomogeneous_map_rename (Sigma.mk i) (hI i)

private lemma ideal_map_rename_equiv_ne_bot {A B k : Type u} [Field k]
    (e : A ≃ B) {I : Ideal (MvPolynomial A k)} (hbot : I ≠ ⊥) :
    Ideal.map (MvPolynomial.rename e).toRingHom I ≠ ⊥ := by
  intro hmap
  apply hbot
  have hcomp : ((MvPolynomial.rename e.symm).toRingHom).comp
      (MvPolynomial.rename e).toRingHom = RingHom.id (MvPolynomial A k) := by
    ext x
    · simp
    · simp
  have h1 : Ideal.map (MvPolynomial.rename e.symm).toRingHom
      (Ideal.map (MvPolynomial.rename e).toRingHom I) = I := by
    rw [Ideal.map_map, hcomp, Ideal.map_id]
  rw [hmap, Ideal.map_bot] at h1
  exact h1.symm

private lemma ideal_map_rename_equiv_ne_top {A B k : Type u} [Field k]
    (e : A ≃ B) {I : Ideal (MvPolynomial A k)} (htop : I ≠ ⊤) :
    Ideal.map (MvPolynomial.rename e).toRingHom I ≠ ⊤ := by
  intro hmap
  apply htop
  have hcomp : ((MvPolynomial.rename e.symm).toRingHom).comp
      (MvPolynomial.rename e).toRingHom = RingHom.id (MvPolynomial A k) := by
    ext x
    · simp
    · simp
  have h1 : Ideal.map (MvPolynomial.rename e.symm).toRingHom
      (Ideal.map (MvPolynomial.rename e).toRingHom I) = I := by
    rw [Ideal.map_map, hcomp, Ideal.map_id]
  rw [hmap, Ideal.map_top] at h1
  exact h1.symm

private lemma disjointSum_binary_ne_bot {V₁ V₂ k : Type u} [Field k]
    {I₁ : Ideal (MvPolynomial V₁ k)} (hI₁ : I₁ ≠ ⊥) (I₂ : Ideal (MvPolynomial V₂ k)) :
    Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
      Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂ ≠ ⊥ := by
  intro hbot
  apply hI₁
  rw [Submodule.eq_bot_iff]
  intro f hf
  have h0 : MvPolynomial.rename Sum.inl f ∈
      Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
        Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂ :=
    Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf)
  rw [hbot, Submodule.mem_bot] at h0
  exact MvPolynomial.rename_injective Sum.inl Sum.inl_injective (h0.trans (map_zero _).symm)

private lemma disjointSum_binary_ne_top {V₁ V₂ k : Type u} [Field k] [Finite V₁] [Finite V₂]
    {I₁ : Ideal (MvPolynomial V₁ k)} (hI₁ : I₁.IsHomogeneous (TauCeti.mvPolynomialGrade V₁ k))
    (hI₁top : I₁ ≠ ⊤)
    {I₂ : Ideal (MvPolynomial V₂ k)} (hI₂ : I₂.IsHomogeneous (TauCeti.mvPolynomialGrade V₂ k))
    (hI₂top : I₂ ≠ ⊤) :
    Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
      Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂ ≠ ⊤ := by
  intro htop
  have : Nontrivial (MvPolynomial V₁ k ⧸ I₁) := Ideal.Quotient.nontrivial_iff.mpr hI₁top
  have : Nontrivial (MvPolynomial V₂ k ⧸ I₂) := Ideal.Quotient.nontrivial_iff.mpr hI₂top
  have h1 : TauCeti.polyReg (TauCeti.quotientIdealObj V₁ k I₁ hI₁) ≠ ⊥ := fun h ↦
    not_subsingleton (MvPolynomial V₁ k ⧸ I₁) ((TauCeti.polyReg_eq_bot_iff _).mp h)
  have h2 : TauCeti.polyReg (TauCeti.quotientIdealObj V₂ k I₂ hI₂) ≠ ⊥ := fun h ↦
    not_subsingleton (MvPolynomial V₂ k ⧸ I₂) ((TauCeti.polyReg_eq_bot_iff _).mp h)
  have hsum := TauCeti.polyReg_quotientIdealObj_disjointSum I₁ hI₁ I₂ hI₂
  have hsub : Subsingleton (MvPolynomial (V₁ ⊕ V₂) k ⧸
      (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
        Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)) := by
    rw [htop]
    exact Ideal.Quotient.subsingleton_iff.mpr rfl
  have hbot : TauCeti.polyReg (TauCeti.quotientIdealObj (V₁ ⊕ V₂) k _
      ((TauCeti.isHomogeneous_map_rename Sum.inl hI₁).sup
        (TauCeti.isHomogeneous_map_rename Sum.inr hI₂))) = ⊥ :=
    (TauCeti.polyReg_eq_bot_iff _).mpr hsub
  rw [hbot] at hsum
  cases hr₁ : TauCeti.polyReg (TauCeti.quotientIdealObj V₁ k I₁ hI₁) with
  | bot => exact h1 hr₁
  | coe a₁ =>
      cases hr₂ : TauCeti.polyReg (TauCeti.quotientIdealObj V₂ k I₂ hI₂) with
      | bot => exact h2 hr₂
      | coe a₂ =>
          rw [hr₁, hr₂, ← WithBot.coe_add] at hsum
          exact WithBot.bot_ne_coe hsum

private def finZeroSigmaEquiv (V : Fin 1 → Type u) : V 0 ≃ Σ i : Fin 1, V i where
  toFun x := ⟨0, x⟩
  invFun p := (Fin.eq_zero p.1).symm ▸ p.2
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨i, x⟩
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rfl

private def finSuccSigmaSumEquiv {n : ℕ} (V : Fin (n + 2) → Type u) :
    (Σ j : Fin (n + 1), V j.castSucc) ⊕ V (Fin.last (n + 1)) ≃ Σ i : Fin (n + 2), V i where
  toFun
    | Sum.inl ⟨j, x⟩ => ⟨j.castSucc, x⟩
    | Sum.inr y => ⟨Fin.last (n + 1), y⟩
  invFun p :=
    Fin.lastCases (motive := fun i ↦ V i → (Σ j : Fin (n + 1), V j.castSucc) ⊕ V (Fin.last (n + 1)))
      Sum.inr (fun j x ↦ Sum.inl ⟨j, x⟩) p.1 p.2
  left_inv s := by
    rcases s with ⟨j, x⟩ | y <;> simp
  right_inv p := by
    rcases p with ⟨i, x⟩
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp

/-- Iterated disjoint-variable Künneth theorem (`lem:4`) over `Fin (n + 1)`. -/
theorem disjointSum_fin_succ : ∀ (n : ℕ) (V : Fin (n + 1) → Type u) [∀ i, Finite (V i)]
    {k : Type u} [Field k] (I : ∀ i : Fin (n + 1), Ideal (MvPolynomial (V i) k))
    (hI : ∀ i, (I i).IsHomogeneous (TauCeti.mvPolynomialGrade (V i) k)),
    (∀ i, I i ≠ ⊥) → (∀ i, I i ≠ ⊤) →
    let S := ⨆ i : Fin (n + 1), Ideal.map (MvPolynomial.rename (Sigma.mk i)).toRingHom (I i)
    (S ≠ ⊥ ∧ S ≠ ⊤) ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Σ i, V i) k S
          (Ideal.IsHomogeneous.iSup fun i ↦ TauCeti.isHomogeneous_map_rename (Sigma.mk i) (hI i))) +
          ((n : ℤ) : WithBot ℤ) =
        ∑ i : Fin (n + 1), TauCeti.polyReg (TauCeti.ofIdealObj (V i) k (I i) (hI i)) ∧
      TauCeti.polyPd (TauCeti.ofIdealObj (Σ i, V i) k S
          (Ideal.IsHomogeneous.iSup fun i ↦ TauCeti.isHomogeneous_map_rename (Sigma.mk i) (hI i))) =
        (∑ i : Fin (n + 1), TauCeti.polyPd (TauCeti.ofIdealObj (V i) k (I i) (hI i))) +
          ((n : ℕ) : WithBot ℕ)
  | 0, V, _, k, _, I, hI, hbot, htop => by
      let e := finZeroSigmaEquiv V
      let S := ⨆ i : Fin 1, Ideal.map (MvPolynomial.rename (Sigma.mk i)).toRingHom (I i)
      have hmap : Ideal.map (MvPolynomial.rename e).toRingHom (I 0) = S := by
        dsimp [S]
        rw [iSup_unique]
        rfl
      have hSbot : S ≠ ⊥ := hmap ▸ ideal_map_rename_equiv_ne_bot e (hbot 0)
      have hStop : S ≠ ⊤ := hmap ▸ ideal_map_rename_equiv_ne_top e (htop 0)
      have hreg := TauCeti.polyReg_ofIdealObj_renameEquiv e (I 0) (hI 0)
      have hpd := TauCeti.polyPd_ofIdealObj_renameEquiv e (I 0) (hI 0)
      refine ⟨⟨hSbot, hStop⟩, ?_, ?_⟩
      · rw [polyReg_of_ideal_eq'' (isHomogeneous_iSup_map_rename hI)
          (TauCeti.isHomogeneous_map_rename e (hI 0)) hmap.symm, hreg, Fin.sum_univ_one]
        change TauCeti.polyReg (TauCeti.ofIdealObj (V 0) k (I 0) (hI 0)) + (0 : WithBot ℤ) = _
        rw [add_zero]
      · rw [polyPd_of_ideal_eq'' (isHomogeneous_iSup_map_rename hI)
          (TauCeti.isHomogeneous_map_rename e (hI 0)) hmap.symm, hpd, Fin.sum_univ_one]
        change TauCeti.polyPd (TauCeti.ofIdealObj (V 0) k (I 0) (hI 0)) =
          TauCeti.polyPd (TauCeti.ofIdealObj (V 0) k (I 0) (hI 0)) + (0 : WithBot ℕ)
        rw [add_zero]
  | n + 1, V, _, k, _, I, hI, hbot, htop => by
      let V' : Fin (n + 1) → Type u := fun j ↦ V j.castSucc
      let I' : ∀ j : Fin (n + 1), Ideal (MvPolynomial (V' j) k) := fun j ↦ I j.castSucc
      have hI' : ∀ j, (I' j).IsHomogeneous (TauCeti.mvPolynomialGrade (V' j) k) :=
        fun j ↦ hI j.castSucc
      have hbot' : ∀ j, I' j ≠ ⊥ := fun j ↦ hbot j.castSucc
      have htop' : ∀ j, I' j ≠ ⊤ := fun j ↦ htop j.castSucc
      have ih := disjointSum_fin_succ n V' I' hI' hbot' htop'
      let S₁ := ⨆ j : Fin (n + 1), Ideal.map (MvPolynomial.rename (Sigma.mk j)).toRingHom (I' j)
      let S₂ := I (Fin.last (n + 1))
      have hS₁hom := isHomogeneous_iSup_map_rename hI'
      have hS₂hom := hI (Fin.last (n + 1))
      obtain ⟨⟨hS₁bot, hS₁top⟩, hreg_ih, hpd_ih⟩ := ih
      have hS₂bot : S₂ ≠ ⊥ := hbot (Fin.last (n + 1))
      have hS₂top : S₂ ≠ ⊤ := htop (Fin.last (n + 1))
      let e := finSuccSigmaSumEquiv V
      let J := Ideal.map (MvPolynomial.rename Sum.inl).toRingHom S₁ ⊔
        Ideal.map (MvPolynomial.rename Sum.inr).toRingHom S₂
      have hJhom : J.IsHomogeneous (TauCeti.mvPolynomialGrade _ k) :=
        (TauCeti.isHomogeneous_map_rename Sum.inl hS₁hom).sup
          (TauCeti.isHomogeneous_map_rename Sum.inr hS₂hom)
      have hJbot : J ≠ ⊥ := disjointSum_binary_ne_bot hS₁bot S₂
      have hJtop : J ≠ ⊤ := disjointSum_binary_ne_top hS₁hom hS₁top hS₂hom hS₂top
      let S := ⨆ i : Fin (n + 2), Ideal.map (MvPolynomial.rename (Sigma.mk i)).toRingHom (I i)
      have hmap : Ideal.map (MvPolynomial.rename (R := k) e).toRingHom J = S := by
        have hleft : Ideal.map (MvPolynomial.rename (R := k) e).toRingHom
            (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom S₁) =
            ⨆ j : Fin (n + 1),
              Ideal.map (MvPolynomial.rename (Sigma.mk j.castSucc)).toRingHom (I j.castSucc) := by
          dsimp [S₁]
          rw [Ideal.map_iSup, Ideal.map_iSup]
          refine iSup_congr fun j ↦ ?_
          rw [Ideal.map_map, Ideal.map_map]
          congr 1
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro x; simp [e, finSuccSigmaSumEquiv]
        have hright : Ideal.map (MvPolynomial.rename (R := k) e).toRingHom
            (Ideal.map (MvPolynomial.rename Sum.inr).toRingHom S₂) =
            Ideal.map (MvPolynomial.rename (Sigma.mk (Fin.last (n + 1)))).toRingHom S₂ := by
          rw [Ideal.map_map]
          congr 1
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro x; simp [e, finSuccSigmaSumEquiv]
        have hiSup_split : S = (⨆ j : Fin (n + 1),
            Ideal.map (MvPolynomial.rename (Sigma.mk j.castSucc)).toRingHom (I j.castSucc)) ⊔
            Ideal.map (MvPolynomial.rename (Sigma.mk (Fin.last (n + 1)))).toRingHom S₂ := by
          let g : Fin (n + 2) → Ideal (MvPolynomial (Σ i : Fin (n + 2), V i) k) :=
            fun i ↦ Ideal.map (MvPolynomial.rename (Sigma.mk i)).toRingHom (I i)
          let g' : Fin (n + 1) → Ideal (MvPolynomial (Σ i : Fin (n + 2), V i) k) :=
            fun j ↦ g j.castSucc
          change (⨆ i : Fin (n + 2), g i) = (⨆ j : Fin (n + 1), g' j) ⊔ g (Fin.last (n + 1))
          refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le (iSup_le fun j ↦ ?_) ?_)
          · induction i using Fin.lastCases with
            | last => exact le_sup_right
            | cast j => exact le_sup_of_le_left (le_iSup g' j)
          · exact le_iSup g j.castSucc
          · exact le_iSup g (Fin.last (n + 1))
        dsimp [J]
        rw [Ideal.map_sup]
        exact (congrArg₂ (· ⊔ ·) hleft hright).trans hiSup_split.symm
      have hSbot : S ≠ ⊥ := hmap ▸ ideal_map_rename_equiv_ne_bot e hJbot
      have hStop : S ≠ ⊤ := hmap ▸ ideal_map_rename_equiv_ne_top e hJtop
      have ⟨hpd_bin, hreg_bin⟩ := lem_4_disjointSum_ideal (k := k) hS₁hom hS₁bot hS₁top
        hS₂hom hS₂bot hS₂top
      have hreg_e := TauCeti.polyReg_ofIdealObj_renameEquiv e J hJhom
      have hpd_e := TauCeti.polyPd_ofIdealObj_renameEquiv e J hJhom
      refine ⟨⟨hSbot, hStop⟩, ?_, ?_⟩
      · have hreg_S : TauCeti.polyReg (TauCeti.ofIdealObj (Σ i, V i) k S
            (isHomogeneous_iSup_map_rename hI)) =
            TauCeti.polyReg (TauCeti.ofIdealObj _ k J hJhom) := by
          rw [polyReg_of_ideal_eq'' (isHomogeneous_iSup_map_rename hI)
            (TauCeti.isHomogeneous_map_rename e hJhom) hmap.symm, hreg_e]
        have hstep : TauCeti.polyReg (TauCeti.ofIdealObj _ k J hJhom) + (1 : WithBot ℤ) =
            TauCeti.polyReg (TauCeti.ofIdealObj (Σ j, V' j) k S₁ hS₁hom) +
              TauCeti.polyReg (TauCeti.ofIdealObj (V (Fin.last (n + 1))) k S₂ hS₂hom) :=
          hreg_bin
        have hcast : ((n : ℤ) : WithBot ℤ) + (1 : WithBot ℤ) =
            (((n + 1 : ℕ) : ℤ) : WithBot ℤ) := by
          rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_eq_coe]; push_cast; ring
        calc TauCeti.polyReg (TauCeti.ofIdealObj (Σ i, V i) k S
              (isHomogeneous_iSup_map_rename hI)) + (((n + 1 : ℕ) : ℤ) : WithBot ℤ)
            = (TauCeti.polyReg (TauCeti.ofIdealObj _ k J hJhom) + (1 : WithBot ℤ)) +
                ((n : ℤ) : WithBot ℤ) := by
              rw [hreg_S, ← hcast]; abel
          _ = (TauCeti.polyReg (TauCeti.ofIdealObj (Σ j, V' j) k S₁ hS₁hom) +
                ((n : ℤ) : WithBot ℤ)) +
                TauCeti.polyReg (TauCeti.ofIdealObj (V (Fin.last (n + 1))) k S₂ hS₂hom) := by
              rw [hstep]; abel
          _ = (∑ j : Fin (n + 1), TauCeti.polyReg (TauCeti.ofIdealObj (V' j) k (I' j) (hI' j))) +
                TauCeti.polyReg (TauCeti.ofIdealObj (V (Fin.last (n + 1))) k S₂ hS₂hom) := by
              rw [hreg_ih]
          _ = ∑ i : Fin (n + 2), TauCeti.polyReg (TauCeti.ofIdealObj (V i) k (I i) (hI i)) :=
              (Fin.sum_univ_castSucc fun i ↦
                TauCeti.polyReg (TauCeti.ofIdealObj (V i) k (I i) (hI i))).symm
      · have hpd_S : TauCeti.polyPd (TauCeti.ofIdealObj (Σ i, V i) k S
            (isHomogeneous_iSup_map_rename hI)) =
            TauCeti.polyPd (TauCeti.ofIdealObj _ k J hJhom) := by
          rw [polyPd_of_ideal_eq'' (isHomogeneous_iSup_map_rename hI)
            (TauCeti.isHomogeneous_map_rename e hJhom) hmap.symm, hpd_e]
        have hstep : TauCeti.polyPd (TauCeti.ofIdealObj _ k J hJhom) =
            TauCeti.polyPd (TauCeti.ofIdealObj (Σ j, V' j) k S₁ hS₁hom) +
              TauCeti.polyPd (TauCeti.ofIdealObj (V (Fin.last (n + 1))) k S₂ hS₂hom) +
              (1 : WithBot ℕ) :=
          hpd_bin
        have hcast : ((n : ℕ) : WithBot ℕ) + (1 : WithBot ℕ) = ((n + 1 : ℕ) : WithBot ℕ) := by
          rw [← Nat.cast_one, ← Nat.cast_add]
        calc TauCeti.polyPd (TauCeti.ofIdealObj (Σ i, V i) k S
              (isHomogeneous_iSup_map_rename hI))
            = (TauCeti.polyPd (TauCeti.ofIdealObj (Σ j, V' j) k S₁ hS₁hom) +
                TauCeti.polyPd (TauCeti.ofIdealObj (V (Fin.last (n + 1))) k S₂ hS₂hom)) +
                (1 : WithBot ℕ) := by
              rw [hpd_S, hstep]
          _ = ((∑ j : Fin (n + 1), TauCeti.polyPd (TauCeti.ofIdealObj (V' j) k (I' j) (hI' j))) +
                TauCeti.polyPd (TauCeti.ofIdealObj (V (Fin.last (n + 1))) k S₂ hS₂hom)) +
                (((n : ℕ) : WithBot ℕ) + (1 : WithBot ℕ)) := by
              rw [hpd_ih]; abel
          _ = (∑ i : Fin (n + 2), TauCeti.polyPd (TauCeti.ofIdealObj (V i) k (I i) (hI i))) +
                ((n + 1 : ℕ) : WithBot ℕ) := by
              rw [hcast, ← Fin.sum_univ_castSucc fun i ↦
                TauCeti.polyPd (TauCeti.ofIdealObj (V i) k (I i) (hI i))]

/-- Iterated disjoint-variable Künneth theorem (`lem:4`) over any nonempty finite index type `ι`.
-/
theorem disjointSum_fintype {ι : Type u} [Fintype ι] [Nonempty ι] {V : ι → Type u}
    [∀ i, Finite (V i)] {k : Type u} [Field k]
    (I : ∀ i : ι, Ideal (MvPolynomial (V i) k))
    (hI : ∀ i, (I i).IsHomogeneous (TauCeti.mvPolynomialGrade (V i) k))
    (hbot : ∀ i, I i ≠ ⊥) (htop : ∀ i, I i ≠ ⊤) :
    let S := ⨆ i : ι, Ideal.map (MvPolynomial.rename (Sigma.mk i)).toRingHom (I i)
    (S ≠ ⊥ ∧ S ≠ ⊤) ∧
      TauCeti.polyReg (TauCeti.ofIdealObj (Σ i, V i) k S
          (Ideal.IsHomogeneous.iSup fun i ↦ TauCeti.isHomogeneous_map_rename (Sigma.mk i) (hI i))) +
          (((Fintype.card ι - 1 : ℕ) : ℤ) : WithBot ℤ) =
        ∑ i : ι, TauCeti.polyReg (TauCeti.ofIdealObj (V i) k (I i) (hI i)) ∧
      TauCeti.polyPd (TauCeti.ofIdealObj (Σ i, V i) k S
          (Ideal.IsHomogeneous.iSup fun i ↦ TauCeti.isHomogeneous_map_rename (Sigma.mk i) (hI i))) =
        (∑ i : ι, TauCeti.polyPd (TauCeti.ofIdealObj (V i) k (I i) (hI i))) +
          ((Fintype.card ι - 1 : ℕ) : WithBot ℕ) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  have hsub : Fintype.card ι - 1 = n := by omega
  let eι : ι ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  let V' : Fin (n + 1) → Type u := fun j ↦ V (eι.symm j)
  let I' : ∀ j : Fin (n + 1), Ideal (MvPolynomial (V' j) k) := fun j ↦ I (eι.symm j)
  have hI' : ∀ j, (I' j).IsHomogeneous (TauCeti.mvPolynomialGrade (V' j) k) :=
    fun j ↦ hI (eι.symm j)
  have hbot' : ∀ j, I' j ≠ ⊥ := fun j ↦ hbot (eι.symm j)
  have htop' : ∀ j, I' j ≠ ⊤ := fun j ↦ htop (eι.symm j)
  have hfin := disjointSum_fin_succ n V' I' hI' hbot' htop'
  let eSigma : (Σ j : Fin (n + 1), V' j) ≃ (Σ i : ι, V i) := Equiv.sigmaCongrLeft eι.symm
  let S' := ⨆ j : Fin (n + 1), Ideal.map (MvPolynomial.rename (Sigma.mk j)).toRingHom (I' j)
  let S := ⨆ i : ι, Ideal.map (MvPolynomial.rename (Sigma.mk i)).toRingHom (I i)
  have hmap : Ideal.map (MvPolynomial.rename eSigma).toRingHom S' = S := by
    dsimp [S']
    rw [Ideal.map_iSup]
    have hterm : ∀ j : Fin (n + 1),
        Ideal.map (MvPolynomial.rename eSigma).toRingHom
          (Ideal.map (MvPolynomial.rename (Sigma.mk j)).toRingHom (I' j)) =
          Ideal.map (MvPolynomial.rename (Sigma.mk (eι.symm j))).toRingHom (I (eι.symm j)) := by
      intro j
      rw [Ideal.map_map]
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro x; simp; rfl
    let f : ι → Ideal (MvPolynomial (Σ i : ι, V i) k) :=
      fun i ↦ Ideal.map (MvPolynomial.rename (Sigma.mk i)).toRingHom (I i)
    exact (iSup_congr hterm).trans (eι.symm.iSup_comp (g := f))
  obtain ⟨⟨hS'bot, hS'top⟩, hreg', hpd'⟩ := hfin
  have hSbot : S ≠ ⊥ := hmap ▸ ideal_map_rename_equiv_ne_bot eSigma hS'bot
  have hStop : S ≠ ⊤ := hmap ▸ ideal_map_rename_equiv_ne_top eSigma hS'top
  have hreg_e := TauCeti.polyReg_ofIdealObj_renameEquiv eSigma S'
    (isHomogeneous_iSup_map_rename hI')
  have hpd_e := TauCeti.polyPd_ofIdealObj_renameEquiv eSigma S' (isHomogeneous_iSup_map_rename hI')
  have hsum_reg : ∑ j : Fin (n + 1), TauCeti.polyReg (TauCeti.ofIdealObj (V' j) k (I' j) (hI' j)) =
      ∑ i : ι, TauCeti.polyReg (TauCeti.ofIdealObj (V i) k (I i) (hI i)) :=
    eι.symm.sum_comp fun i ↦ TauCeti.polyReg (TauCeti.ofIdealObj (V i) k (I i) (hI i))
  have hsum_pd : ∑ j : Fin (n + 1), TauCeti.polyPd (TauCeti.ofIdealObj (V' j) k (I' j) (hI' j)) =
      ∑ i : ι, TauCeti.polyPd (TauCeti.ofIdealObj (V i) k (I i) (hI i)) :=
    eι.symm.sum_comp fun i ↦ TauCeti.polyPd (TauCeti.ofIdealObj (V i) k (I i) (hI i))
  refine ⟨⟨hSbot, hStop⟩, ?_, ?_⟩
  · rw [polyReg_of_ideal_eq'' (isHomogeneous_iSup_map_rename hI)
      (TauCeti.isHomogeneous_map_rename eSigma (isHomogeneous_iSup_map_rename hI')) hmap.symm,
      hreg_e, hsub, hreg', hsum_reg]
  · rw [polyPd_of_ideal_eq'' (isHomogeneous_iSup_map_rename hI)
      (TauCeti.isHomogeneous_map_rename eSigma (isHomogeneous_iSup_map_rename hI')) hmap.symm,
      hpd_e, hsub, hpd', hsum_pd]

end IteratedDisjointSum

/-! ### 2. Weakly connected component decomposition (`thm:4` and `cor:3`) -/

section GeneralUnicyclic

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private def wccSigmaEquiv {V : Type u} (D : Digraph V) : (Σ W : D.WCC, W.carrier) ≃ V where
  toFun p := p.2.1
  invFun v := ⟨D.toWCC v, ⟨v, Digraph.WCC.mem_carrier_self D v⟩⟩
  left_inv p := by
    rcases p with ⟨W, ⟨v, hv⟩⟩
    have hW : D.toWCC v = W := Digraph.WCC.mem_carrier.mp hv
    subst hW
    rfl
  right_inv _ := rfl

private theorem weightedEdgeIdeal_eq_map_wcc {V k : Type u} [Field k]
    (D : Digraph V) (w : V → ℕ) :
    let I_W : ∀ W : D.WCC, Ideal (MvPolynomial W.carrier k) := fun W ↦
      MvPolynomial.weightedEdgeIdeal k (D.induce W.carrier) (fun x ↦ w x.1)
    Ideal.map (MvPolynomial.rename (wccSigmaEquiv D)).toRingHom
        (⨆ W : D.WCC, Ideal.map (MvPolynomial.rename
          (@Sigma.mk D.WCC (fun W' : D.WCC ↦ W'.carrier) W)).toRingHom (I_W W)) =
      MvPolynomial.weightedEdgeIdeal k D w := by
  intro I_W
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    refine iSup_le fun W ↦ ?_
    rw [Ideal.map_le_iff_le_comap]
    dsimp [I_W]
    rw [MvPolynomial.weightedEdgeIdeal_def, Ideal.span_le]
    rintro _ ⟨a, b, hab, rfl⟩
    change (MvPolynomial.rename (wccSigmaEquiv D))
      (MvPolynomial.rename (@Sigma.mk D.WCC (fun W' : D.WCC ↦ W'.carrier) W)
        (MvPolynomial.weightedEdgeMonomial k (fun x ↦ w x.1) a b)) ∈
        MvPolynomial.weightedEdgeIdeal k D w
    rw [MvPolynomial.weightedEdgeMonomial_def, map_mul, map_pow, MvPolynomial.rename_X,
      MvPolynomial.rename_X, map_mul, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_X]
    exact MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal k w (Digraph.induce_adj.mp hab)
  · rw [MvPolynomial.weightedEdgeIdeal_def, Ideal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    let W := D.toWCC u
    have hu : u ∈ W.carrier := Digraph.WCC.mem_carrier_self D u
    have hv : v ∈ W.carrier := Digraph.WCC.mem_carrier_of_adj_left hu huv
    have hgen : MvPolynomial.weightedEdgeMonomial k (fun x : W.carrier ↦ w x.1) ⟨u, hu⟩ ⟨v, hv⟩ ∈
        I_W W :=
      MvPolynomial.weightedEdgeMonomial_mem_weightedEdgeIdeal (D := D.induce W.carrier) k
        (fun x : W.carrier ↦ w x.1) (Digraph.induce_adj.mpr huv)
    have hmem : MvPolynomial.rename (@Sigma.mk D.WCC (fun W' : D.WCC ↦ W'.carrier) W)
        (MvPolynomial.weightedEdgeMonomial k (fun x : W.carrier ↦ w x.1) ⟨u, hu⟩ ⟨v, hv⟩) ∈
        ⨆ W' : D.WCC, Ideal.map (MvPolynomial.rename
          (@Sigma.mk D.WCC (fun W'' : D.WCC ↦ W''.carrier) W')).toRingHom (I_W W') :=
      Submodule.mem_iSup_of_mem W (Ideal.mem_map_of_mem _ hgen)
    have himg := Ideal.mem_map_of_mem (MvPolynomial.rename (wccSigmaEquiv D)).toRingHom hmem
    simpa [MvPolynomial.weightedEdgeMonomial_def, wccSigmaEquiv] using himg

private lemma induce_wcc_isSource_iff {V : Type u} {D : Digraph V} {W : D.WCC} (x : W.carrier) :
    (D.induce W.carrier).IsSource x ↔ D.IsSource x.1 := by
  constructor
  · intro hs y hyx
    have hy : y ∈ W.carrier := Digraph.WCC.mem_carrier_of_adj_right x.2 hyx
    exact hs.not_adj ⟨y, hy⟩ (Digraph.induce_adj.mpr hyx)
  · intro hs y hyx
    exact hs.not_adj y.1 (Digraph.induce_adj.mp hyx)

private lemma induce_wcc_outDegree {V : Type u} [Fintype V] {D : Digraph V} {W : D.WCC}
    [Fintype W.carrier] (x : W.carrier) : (D.induce W.carrier).outDegree x = D.outDegree x.1 := by
  have hset : Subtype.val '' (D.induce W.carrier).outNeighborSet x = D.outNeighborSet x.1 := by
    ext y
    simp only [Set.mem_image, Digraph.mem_outNeighborSet_iff, Subtype.exists, Digraph.induce_adj]
    exact ⟨fun ⟨z, _, hxz, hzy⟩ ↦ hzy ▸ hxz,
      fun hxy ↦ ⟨y, Digraph.WCC.mem_carrier_of_adj_left x.2 hxy, hxy, rfl⟩⟩
  rw [Digraph.outDegree_def, Digraph.outDegree_def, ← hset,
    Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma induce_wcc_inDegree {V : Type u} [Fintype V] {D : Digraph V} {W : D.WCC}
    [Fintype W.carrier] (x : W.carrier) : (D.induce W.carrier).inDegree x = D.inDegree x.1 := by
  have hset : Subtype.val '' (D.induce W.carrier).inNeighborSet x = D.inNeighborSet x.1 := by
    ext y
    simp only [Set.mem_image, Digraph.mem_inNeighborSet_iff, Subtype.exists, Digraph.induce_adj]
    exact ⟨fun ⟨z, _, hzx, hzy⟩ ↦ hzy ▸ hzx,
      fun hyx ↦ ⟨y, Digraph.WCC.mem_carrier_of_adj_right x.2 hyx, hyx, rfl⟩⟩
  rw [Digraph.inDegree_def, Digraph.inDegree_def, ← hset,
    Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma sum_wcc_arcCount {V : Type u} [Fintype V] (D : Digraph V) [Fintype D.WCC]
    [∀ W : D.WCC, Fintype W.carrier] :
    ∑ W : D.WCC, (D.induce W.carrier).arcCount = D.arcCount := by
  classical
  let eArc :
      (Σ W : D.WCC, { p : W.carrier × W.carrier // (D.induce W.carrier).Adj p.1 p.2 }) ≃
        { p : V × V // D.Adj p.1 p.2 } :=
    { toFun := fun ⟨_, ⟨p, hp⟩⟩ ↦ ⟨(p.1.1, p.2.1), Digraph.induce_adj.mp hp⟩
      invFun := fun ⟨p, hp⟩ ↦
        ⟨D.toWCC p.1,
          ⟨(⟨p.1, Digraph.WCC.mem_carrier_self D p.1⟩,
            ⟨p.2, Digraph.WCC.mem_carrier_of_adj_left (Digraph.WCC.mem_carrier_self D p.1) hp⟩),
            Digraph.induce_adj.mpr hp⟩⟩
      left_inv := fun ⟨W, ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hp⟩⟩ ↦ by
        have hW : D.toWCC a = W := Digraph.WCC.mem_carrier.mp ha
        subst hW
        rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hcard : Fintype.card
      (Σ W : D.WCC, { p : W.carrier × W.carrier // (D.induce W.carrier).Adj p.1 p.2 }) =
      Fintype.card { p : V × V // D.Adj p.1 p.2 } :=
    Fintype.card_congr eArc
  have hcard_D : Fintype.card { p : V × V // D.Adj p.1 p.2 } = D.arcCount := by
    rw [Digraph.arcCount_eq_card_filter, Fintype.card_subtype]
  have hcard_W : ∀ W : D.WCC,
      Fintype.card { p : W.carrier × W.carrier // (D.induce W.carrier).Adj p.1 p.2 } =
        (D.induce W.carrier).arcCount := fun W ↦ by
    rw [Digraph.arcCount_eq_card_filter, Fintype.card_subtype]
  rw [Fintype.card_sigma, hcard_D] at hcard
  exact (Finset.sum_congr rfl fun W _ ↦ (hcard_W W).symm).trans hcard

private lemma sum_wcc_card {V : Type u} [Fintype V] (D : Digraph V) [Fintype D.WCC]
    [∀ W : D.WCC, Fintype W.carrier] :
    ∑ W : D.WCC, Fintype.card W.carrier = Fintype.card V := by
  simpa only [Fintype.card_sigma] using Fintype.card_congr (wccSigmaEquiv D)

private lemma sum_wcc_weight {V : Type u} [Fintype V] (D : Digraph V) [Fintype D.WCC]
    [∀ W : D.WCC, Fintype W.carrier] (w : V → ℕ) :
    ∑ W : D.WCC, ∑ x : W.carrier, (w x.1 : ℤ) = ∑ v : V, (w v : ℤ) := by
  have hsig : ∑ p : (Σ W : D.WCC, W.carrier), (w p.2.1 : ℤ) =
      ∑ W : D.WCC, ∑ x : W.carrier, (w x.1 : ℤ) :=
    Fintype.sum_sigma (f := fun p : (Σ W : D.WCC, W.carrier) ↦ (w p.2.1 : ℤ))
  exact hsig.symm.trans ((wccSigmaEquiv D).sum_comp fun v ↦ (w v : ℤ))

private lemma withBotInt_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∑ i ∈ s, ((f i : ℤ) : WithBot ℤ) = ((∑ i ∈ s, f i : ℤ) : WithBot ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← WithBot.coe_add]

private lemma withBotNat_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, ((f i : ℕ) : WithBot ℕ) = ((∑ i ∈ s, f i : ℕ) : WithBot ℕ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, ← Nat.cast_add]

private lemma isAttachedUnicyclic_exists_adj {V : Type*} {D : Digraph V} {C : Finset V}
    (h : IsAttachedUnicyclic D C) : ∃ u v : V, D.Adj u v := by
  rcases h with ⟨h3, ⟨e, he⟩, _, _, _⟩
  have : NeZero C.card := ⟨by omega⟩
  exact ⟨(e.symm 0).1, (e.symm 1).1, (he _ _).mpr (by simp)⟩

/-- **Theorem 3.5** (`thm:4`, `main.tex:1092-1098`; Intro Theorem 2, `main.tex:671-677`, repaired):
projective dimension and regularity of the edge ideal of a (possibly disconnected) vertex-weighted
oriented unicyclic graph `D` satisfying `IsOrientedUnicyclic D` (one attached unicyclic component
and nontrivial outward-directed rooted-tree remaining components), `w v ≥ 1`, `w s = 1` at sources
(`main.tex:645,735`), and `w v ≥ 2` whenever `¬ D.IsSource v` and `d(v) ≠ 1`. -/
theorem thm_4_isOrientedUnicyclic {V k : Type u} [Field k] [Fintype V]
    {D : Digraph V} (hU : IsOrientedUnicyclic D) {w : V → ℕ}
    (hw_pos : ∀ v : V, 1 ≤ w v) (hw_src : ∀ v : V, D.IsSource v → w v = 1)
    (hw_deg : ∀ v : V, ¬ D.IsSource v → D.outDegree v + D.inDegree v ≠ 1 → 2 ≤ w v) :
    TauCeti.polyReg (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
      ((((∑ v : V, (w v : ℤ)) - (D.arcCount : ℤ) + 1 : ℤ)) : WithBot ℤ) ∧
    TauCeti.polyPd (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
      ((D.arcCount - 1 : ℕ) : WithBot ℕ) := by
  classical
  let _ := Fintype.ofFinite D.WCC
  let _ : ∀ W : D.WCC, Fintype W.carrier := fun _ ↦ Fintype.ofFinite _
  rcases hU with ⟨W₀, ⟨C₀, hC₀⟩, hrest⟩
  have : Nonempty D.WCC := ⟨W₀⟩
  let I_W : ∀ W : D.WCC, Ideal (MvPolynomial W.carrier k) := fun W ↦
    MvPolynomial.weightedEdgeIdeal k (D.induce W.carrier) (fun x ↦ w x.1)
  have hI_hom : ∀ W : D.WCC,
      (I_W W).IsHomogeneous (TauCeti.mvPolynomialGrade W.carrier k) := fun W ↦
    TauCeti.isHomogeneous_ideal_of_isMonomialIdeal W.carrier k
      (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k _ _)
  have hW_adj : ∀ W : D.WCC, ∃ a b : W.carrier, (D.induce W.carrier).Adj a b := fun W ↦ by
    by_cases hW : W = W₀
    · subst hW; exact isAttachedUnicyclic_exists_adj hC₀
    · exact (hrest W hW).2
  have hI_bot : ∀ W : D.WCC, I_W W ≠ ⊥ := fun W ↦
    (MvPolynomial.weightedEdgeIdeal_ne_bot_iff (R := k)).mpr (hW_adj W)
  have hI_top : ∀ W : D.WCC, I_W W ≠ ⊤ := fun W ↦
    MvPolynomial.weightedEdgeIdeal_ne_top k _ _
  have hW_eval : ∀ W : D.WCC,
      TauCeti.polyReg (TauCeti.ofIdealObj W.carrier k (I_W W) (hI_hom W)) =
        ((((∑ x : W.carrier, (w x.1 : ℤ)) - ((D.induce W.carrier).arcCount : ℤ) + 1 : ℤ)) :
          WithBot ℤ) ∧
      TauCeti.polyPd (TauCeti.ofIdealObj W.carrier k (I_W W) (hI_hom W)) =
        (((D.induce W.carrier).arcCount - 1 : ℕ) : WithBot ℕ) := by
    intro W
    by_cases hW : W = W₀
    · subst hW
      exact thm_3_isAttachedUnicyclic hC₀ (fun x ↦ hw_pos x.1) fun x hdeg ↦ by
        rw [induce_wcc_outDegree, induce_wcc_inDegree] at hdeg
        exact hw_deg x.1 (fun hs ↦ hC₀.not_isSource x ((induce_wcc_isSource_iff x).mpr hs)) hdeg
    · exact lem_8_weightedRootedTree (hrest W hW).1 (hrest W hW).2
        (fun x ↦ hw_pos x.1)
        (fun x hx ↦ hw_src x.1 ((induce_wcc_isSource_iff x).mp hx))
        (fun x hns hdeg ↦ by
          rw [induce_wcc_outDegree, induce_wcc_inDegree] at hdeg
          exact hw_deg x.1 (fun hs ↦ hns ((induce_wcc_isSource_iff x).mpr hs)) hdeg)
  have hds := disjointSum_fintype (V := fun W : D.WCC ↦ W.carrier) I_W hI_hom hI_bot hI_top
  obtain ⟨⟨hSbot, _⟩, hreg_S, hpd_S⟩ := hds
  let S := ⨆ W : D.WCC, Ideal.map (MvPolynomial.rename
    (@Sigma.mk D.WCC (fun W' : D.WCC ↦ W'.carrier) W)).toRingHom (I_W W)
  have hShom : S.IsHomogeneous (TauCeti.mvPolynomialGrade (Σ W : D.WCC, W.carrier) k) :=
    isHomogeneous_iSup_map_rename (V := fun W : D.WCC ↦ W.carrier) hI_hom
  have heq_D := weightedEdgeIdeal_eq_map_wcc (k := k) D w
  have hreg_e := TauCeti.polyReg_ofIdealObj_renameEquiv (wccSigmaEquiv D) S hShom
  have hpd_e := TauCeti.polyPd_ofIdealObj_renameEquiv (wccSigmaEquiv D) S hShom
  have hreg_eq : TauCeti.polyReg (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
      TauCeti.polyReg (TauCeti.ofIdealObj (Σ W : D.WCC, W.carrier) k S hShom) := by
    rw [polyReg_of_ideal_eq'' _ (TauCeti.isHomogeneous_map_rename (wccSigmaEquiv D) hShom)
      heq_D.symm, hreg_e]
  have hpd_eq : TauCeti.polyPd (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
      (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
        (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) =
      TauCeti.polyPd (TauCeti.ofIdealObj (Σ W : D.WCC, W.carrier) k S hShom) := by
    rw [polyPd_of_ideal_eq'' _ (TauCeti.isHomogeneous_map_rename (wccSigmaEquiv D) hShom)
      heq_D.symm, hpd_e]
  have hm_pos : 1 ≤ Fintype.card D.WCC := Fintype.card_pos
  have harc_W : ∀ W : D.WCC, 1 ≤ (D.induce W.carrier).arcCount := fun W ↦
    Digraph.arcCount_pos_iff.mpr (hW_adj W)
  have harc_sum : ∑ W : D.WCC, (D.induce W.carrier).arcCount = D.arcCount :=
    sum_wcc_arcCount D
  have hw_sum : ∑ W : D.WCC, ∑ x : W.carrier, (w x.1 : ℤ) = ∑ v : V, (w v : ℤ) :=
    sum_wcc_weight D w
  refine ⟨?_, ?_⟩
  · have hD_ne_bot : MvPolynomial.weightedEdgeIdeal k D w ≠ ⊥ := by
      have h := ideal_map_rename_equiv_ne_bot (wccSigmaEquiv D) hSbot
      rwa [← heq_D]
    have hreg_ne_bot : TauCeti.polyReg (TauCeti.ofIdealObj V k
        (MvPolynomial.weightedEdgeIdeal k D w)
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
          (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))) ≠ ⊥ := fun hbot ↦ by
      have hsub := (TauCeti.polyReg_eq_bot_iff _).mp hbot
      apply hD_ne_bot
      rw [Submodule.eq_bot_iff]
      intro x hx
      exact congrArg Subtype.val
        (Subsingleton.elim (⟨x, hx⟩ : MvPolynomial.weightedEdgeIdeal k D w) 0)
    have hsum_reg : ∑ W : D.WCC,
        TauCeti.polyReg (TauCeti.ofIdealObj W.carrier k (I_W W) (hI_hom W)) =
        ((((∑ v : V, (w v : ℤ)) - (D.arcCount : ℤ) + (Fintype.card D.WCC : ℤ)) : ℤ) :
          WithBot ℤ) := by
      have h1 : ∀ W : D.WCC, TauCeti.polyReg (TauCeti.ofIdealObj W.carrier k (I_W W) (hI_hom W)) =
          ((((∑ x : W.carrier, (w x.1 : ℤ)) - ((D.induce W.carrier).arcCount : ℤ) + 1 : ℤ)) :
            WithBot ℤ) := fun W ↦ (hW_eval W).1
      simp_rw [h1, withBotInt_coe_sum]
      rw [WithBot.coe_eq_coe]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one, hw_sum]
      have harc_Z : ∑ W : D.WCC, ((D.induce W.carrier).arcCount : ℤ) = (D.arcCount : ℤ) := by
        exact_mod_cast harc_sum
      rw [harc_Z]
    rw [hreg_eq] at hreg_ne_bot
    cases hr : TauCeti.polyReg (TauCeti.ofIdealObj (Σ W : D.WCC, W.carrier) k S hShom) with
    | bot => exact absurd hr hreg_ne_bot
    | coe r =>
        rw [hreg_eq, hr]
        rw [hr, hsum_reg, ← WithBot.coe_add, WithBot.coe_eq_coe] at hreg_S
        have hm1 : ((Fintype.card D.WCC - 1 : ℕ) : ℤ) = (Fintype.card D.WCC : ℤ) - 1 := by
          omega
        rw [hm1] at hreg_S
        rw [WithBot.coe_eq_coe]
        omega
  · have hsum_pd : ∑ W : D.WCC,
        TauCeti.polyPd (TauCeti.ofIdealObj W.carrier k (I_W W) (hI_hom W)) =
        ((∑ W : D.WCC, ((D.induce W.carrier).arcCount - 1) : ℕ) : WithBot ℕ) := by
      have h1 : ∀ W : D.WCC, TauCeti.polyPd (TauCeti.ofIdealObj W.carrier k (I_W W) (hI_hom W)) =
          (((D.induce W.carrier).arcCount - 1 : ℕ) : WithBot ℕ) := fun W ↦ (hW_eval W).2
      simp_rw [h1, withBotNat_coe_sum]
    have hsum_nat : (∑ W : D.WCC, ((D.induce W.carrier).arcCount - 1)) +
        (Fintype.card D.WCC - 1) = D.arcCount - 1 := by
      have h1 : ∑ W : D.WCC, ((D.induce W.carrier).arcCount - 1 + 1) =
          ∑ W : D.WCC, (D.induce W.carrier).arcCount :=
        Finset.sum_congr rfl fun W _ ↦ Nat.sub_add_cancel (harc_W W)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
        harc_sum] at h1
      have hle : Fintype.card D.WCC ≤ D.arcCount := by omega
      omega
    rw [hpd_eq, hpd_S, hsum_pd, ← Nat.cast_add, hsum_nat]

/-- **Corollary 3.6** (`cor:3`, `main.tex:1115-1118`, repaired): depth of the weighted edge ideal
of a vertex-weighted oriented unicyclic graph satisfying `IsOrientedUnicyclic D`, `w v ≥ 1`,
`w s = 1` at sources, and `w v ≥ 2` whenever `¬ D.IsSource v` and `d(v) ≠ 1` equals its number
of connected components `Nat.card D.WCC`. -/
theorem cor_3_depth_isOrientedUnicyclic {V k : Type u} [Field k] [Fintype V]
    {D : Digraph V} (hU : IsOrientedUnicyclic D) {w : V → ℕ}
    (hw_pos : ∀ v : V, 1 ≤ w v) (hw_src : ∀ v : V, D.IsSource v → w v = 1)
    (hw_deg : ∀ v : V, ¬ D.IsSource v → D.outDegree v + D.inDegree v ≠ 1 → 2 ≤ w v) :
    Ideal.depth (TauCeti.idealOfVars V k)
      (TauCeti.GradedModuleCat.toModuleCat.obj
        (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
          (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
            (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w)))) =
      (Nat.card D.WCC : ℕ∞) := by
  classical
  let _ := Fintype.ofFinite D.WCC
  let _ : ∀ W : D.WCC, Fintype W.carrier := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have ⟨_, hpd⟩ := thm_4_isOrientedUnicyclic (k := k) hU hw_pos hw_src hw_deg
  rcases hU with ⟨W₀, ⟨C₀, hC₀⟩, hrest⟩
  have : Nonempty D.WCC := ⟨W₀⟩
  have harc_W₀ : (D.induce W₀.carrier).arcCount = Fintype.card W₀.carrier :=
    hC₀.arcCount_eq_card
  have harc_rest : ∀ W : D.WCC, W ≠ W₀ →
      (D.induce W.carrier).arcCount + 1 = Fintype.card W.carrier :=
    fun W hW ↦ (hrest W hW).1.arcCount_add_one_eq_card
  have harc_pos : 1 ≤ D.arcCount := by
    obtain ⟨a, b, hab⟩ := isAttachedUnicyclic_exists_adj hC₀
    exact Digraph.arcCount_pos_iff.mpr ⟨a.1, b.1, Digraph.induce_adj.mp hab⟩
  have hcard_rel : D.arcCount + (Fintype.card D.WCC - 1) = Fintype.card V := by
    have hsplit : ∀ W : D.WCC,
        (D.induce W.carrier).arcCount + (if W = W₀ then 0 else 1) = Fintype.card W.carrier := by
      intro W
      by_cases hW : W = W₀
      · subst hW; simp [harc_W₀]
      · simp [hW, harc_rest W hW]
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset D.WCC)) rfl fun W _ ↦ hsplit W
    rw [Finset.sum_add_distrib, sum_wcc_arcCount, sum_wcc_card] at hsum
    have hite : ∑ W : D.WCC, (if W = W₀ then 0 else 1) = Fintype.card D.WCC - 1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun W ↦ if W = W₀ then 0 else 1) (Finset.mem_univ W₀)]
      have h0 : ∑ W ∈ Finset.univ.erase W₀, (if W = W₀ then 0 else 1) =
          ∑ _W ∈ Finset.univ.erase W₀, 1 :=
        Finset.sum_congr rfl fun W hW ↦ by simp [(Finset.mem_erase.mp hW).1]
      rw [h0, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ W₀),
        Finset.card_univ, smul_eq_mul, mul_one]
      simp
    rwa [hite] at hsum
  have hD_ne_bot : MvPolynomial.weightedEdgeIdeal k D w ≠ ⊥ :=
    (MvPolynomial.weightedEdgeIdeal_ne_bot_iff (R := k)).mpr (Digraph.arcCount_pos_iff.mp harc_pos)
  let M := TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
    (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
      (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w))
  have hNontriv : Nontrivial M := by
    rw [nontrivial_iff_exists_ne 0]
    by_contra hnot
    push Not at hnot
    apply hD_ne_bot
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact congrArg Subtype.val (hnot ⟨x, hx⟩)
  have hab := TauCeti.polyPd_add_depth_eq_card M
  have hpd_map : (TauCeti.polyPd M).map (Nat.cast : ℕ → ℕ∞) =
      (((D.arcCount - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    rw [hpd]; rfl
  rw [hpd_map, ← WithBot.coe_add] at hab
  have hab_enat : ((D.arcCount - 1 : ℕ) : ℕ∞) +
      Ideal.depth (TauCeti.idealOfVars V k) (TauCeti.GradedModuleCat.toModuleCat.obj M) =
      (Fintype.card V : ℕ∞) := by
    exact_mod_cast hab
  have heq_card : (Fintype.card V : ℕ∞) =
      ((D.arcCount - 1 : ℕ) : ℕ∞) + (Fintype.card D.WCC : ℕ∞) := by
    have hnat : Fintype.card V = (D.arcCount - 1) + Fintype.card D.WCC := by
      have hm_pos : 1 ≤ Fintype.card D.WCC := Fintype.card_pos (α := D.WCC)
      omega
    rw [hnat, Nat.cast_add]
  rw [heq_card] at hab_enat
  cases hd : Ideal.depth (TauCeti.idealOfVars V k) (TauCeti.GradedModuleCat.toModuleCat.obj M) with
  | top =>
      rw [hd] at hab_enat
      simp only [add_top] at hab_enat
      exact absurd hab_enat.symm (WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, WithTop.coe_ne_top⟩)
  | coe d =>
      rw [hd] at hab_enat
      have hab' : (D.arcCount - 1) + d = (D.arcCount - 1) + Fintype.card D.WCC := by
        exact_mod_cast hab_enat
      have hd_eq : d = Fintype.card D.WCC := add_left_cancel hab'
      rw [hd_eq]

/-- `Fintype.card D.WCC` variant of `cor_3_depth_isOrientedUnicyclic`. -/
theorem cor_3_depth_isOrientedUnicyclic_fintype {V k : Type u} [Field k] [Fintype V]
    {D : Digraph V} [Fintype D.WCC] (hU : IsOrientedUnicyclic D) {w : V → ℕ}
    (hw_pos : ∀ v : V, 1 ≤ w v) (hw_src : ∀ v : V, D.IsSource v → w v = 1)
    (hw_deg : ∀ v : V, ¬ D.IsSource v → D.outDegree v + D.inDegree v ≠ 1 → 2 ≤ w v) :
    Ideal.depth (TauCeti.idealOfVars V k)
      (TauCeti.GradedModuleCat.toModuleCat.obj
        (TauCeti.ofIdealObj V k (MvPolynomial.weightedEdgeIdeal k D w)
          (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k
            (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal k D w)))) =
      (Fintype.card D.WCC : ℕ∞) := by
  rw [← Nat.card_eq_fintype_card]
  exact cor_3_depth_isOrientedUnicyclic hU hw_pos hw_src hw_deg

end GeneralUnicyclic

end Papers.arxiv_2309_10317
