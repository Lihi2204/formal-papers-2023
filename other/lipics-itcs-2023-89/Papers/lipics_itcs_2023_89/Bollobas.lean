module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toniann Pitassi, Morgan Shirley, and Adi
   Shraibman, "The Strength of Equality Oracles in Communication", lipics-itcs-2023-89, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.89. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Bollobás's Two Families Theorem and Binomial Bounds

This module proves Bollobás's Two Families Theorem for finite cross-disjoint set-pair families
and an elementary upper bound `((a + b).choose a : ℝ) ≤ Real.exp (2 * Real.sqrt (a * b))`,
yielding the logarithmic lower bound used in Lemma 20 of Pitassi–Shirley–Shraibman (ITCS 2023).
-/

public section

namespace Papers.lipics_itcs_2023_89

open Finset

section Bollobas

private def sepPerm {m : ℕ} (X Y : Finset (Fin m)) : Finset (Equiv.Perm (Fin m)) :=
  Finset.univ.filter fun π => ∀ x ∈ X, ∀ y ∈ Y, π x < π y

private theorem sepPerm_disjoint {m : ℕ} {X₁ Y₁ X₂ Y₂ : Finset (Fin m)}
    (h₁₂ : ¬Disjoint X₁ Y₂) (h₂₁ : ¬Disjoint X₂ Y₁) :
    Disjoint (sepPerm X₁ Y₁) (sepPerm X₂ Y₂) := by
  rw [Finset.disjoint_left]
  intro π h1 h2
  simp only [sepPerm, mem_filter, mem_univ, true_and] at h1 h2
  obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp h₁₂
  obtain ⟨y, hy2, hy1⟩ := Finset.not_disjoint_iff.mp h₂₁
  have hlt1 := h1 x hx1 y hy1
  have hlt2 := h2 y hy2 x hx2
  omega

private def permAct {m : ℕ} (W : Finset (Fin m)) (τ : Equiv.Perm W)
    (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin m) where
  toFun u := if hu : u ∈ W then π (τ ⟨u, hu⟩) else π u
  invFun v :=
    if hv : π.symm v ∈ W then (τ.symm ⟨π.symm v, hv⟩ : Fin m) else π.symm v
  left_inv u := by
    by_cases hu : u ∈ W
    · simp only [hu, ↓reduceDIte, Equiv.symm_apply_apply]
      have hτ : (τ ⟨u, hu⟩ : Fin m) ∈ W := (τ ⟨u, hu⟩).2
      simp only [hτ, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply]
    · simp only [hu, ↓reduceDIte, Equiv.symm_apply_apply]
  right_inv v := by
    by_cases hv : π.symm v ∈ W
    · simp only [hv, ↓reduceDIte]
      have hτ : (τ.symm ⟨π.symm v, hv⟩ : Fin m) ∈ W := (τ.symm ⟨π.symm v, hv⟩).2
      simp only [hτ, ↓reduceDIte, Subtype.coe_eta, Equiv.apply_symm_apply]
    · simp only [hv, ↓reduceDIte, Equiv.apply_symm_apply]

private theorem permAct_bijective {m : ℕ} (W : Finset (Fin m))
    (τ : Equiv.Perm W) : Function.Bijective (permAct W τ) := by
  refine ⟨fun π₁ π₂ h => ?_, fun π => ?_⟩
  · ext u
    by_cases hu : u ∈ W
    · have h' := congrArg (fun f => (f (τ.symm ⟨u, hu⟩ : Fin m) : ℕ)) h
      simpa [permAct, (τ.symm ⟨u, hu⟩).2] using h'
    · have h' := congrArg (fun f => (f u : ℕ)) h
      simpa [permAct, hu] using h'
  · refine ⟨permAct W τ.symm π, ?_⟩
    ext u
    by_cases hu : u ∈ W
    · simp [permAct, hu]
    · simp [permAct, hu]

private theorem card_sepPerm_mul_factorial {m : ℕ} {X Y : Finset (Fin m)} (hXY : Disjoint X Y) :
    (X.card + Y.card).factorial * (sepPerm X Y).card =
      m.factorial * (X.card.factorial * Y.card.factorial) := by
  classical
  set W : Finset (Fin m) := X ∪ Y
  have hWcard : W.card = X.card + Y.card := Finset.card_union_of_disjoint hXY
  have hsum_left :
      ∑ τ : Equiv.Perm W, ∑ π : Equiv.Perm (Fin m),
          (if permAct W τ π ∈ sepPerm X Y then (1 : ℕ) else 0) =
        (X.card + Y.card).factorial * (sepPerm X Y).card := by
    have hinner (τ : Equiv.Perm W) :
        ∑ π : Equiv.Perm (Fin m), (if permAct W τ π ∈ sepPerm X Y then (1 : ℕ) else 0) =
          (sepPerm X Y).card := by
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun π _ => permAct W τ π)
        (fun π hπ => by simpa using hπ)
        (fun π₁ _ π₂ _ h => (permAct_bijective W τ).1 h)
        (fun π' hπ' => ?_)
      obtain ⟨π, hπ⟩ := (permAct_bijective W τ).2 π'
      exact ⟨π, by simpa [hπ] using hπ', hπ⟩
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_coe,
      hWcard, smul_eq_mul]
  have hsum_right :
      ∑ π : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm W,
          (if permAct W τ π ∈ sepPerm X Y then (1 : ℕ) else 0) =
        m.factorial * (X.card.factorial * Y.card.factorial) := by
    let eX : X ≃ Fin X.card := Fintype.equivFinOfCardEq (Fintype.card_coe X)
    let eY : Y ≃ Fin Y.card := Fintype.equivFinOfCardEq (Fintype.card_coe Y)
    have hinner (π : Equiv.Perm (Fin m)) :
        ∑ τ : Equiv.Perm W, (if permAct W τ π ∈ sepPerm X Y then (1 : ℕ) else 0) =
          X.card.factorial * Y.card.factorial := by
      set S : Finset ℕ := W.image fun w => (π w : ℕ)
      have hScard : S.card = X.card + Y.card := by
        rw [Finset.card_image_of_injective W (fun u v huv =>
          π.injective (Fin.ext huv)), hWcard]
      let o := S.orderIsoOfFin hScard
      let f : W ≃ Fin (X.card + Y.card) :=
        { toFun := fun w => o.symm ⟨(π w : ℕ), Finset.mem_image_of_mem _ w.2⟩
          invFun := fun i => ⟨π.symm ⟨(o i : ℕ), by
            obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (o i).2
            rw [← hw]
            exact (π w).2⟩, by
            obtain ⟨w, hw, hw_eq⟩ := Finset.mem_image.mp (o i).2
            have hwe : π.symm ⟨(o i : ℕ), by rw [← hw_eq]; exact (π w).2⟩ = w :=
              (Equiv.symm_apply_eq π).mpr (Fin.ext hw_eq.symm)
            simpa [hwe] using hw⟩
          left_inv := fun w => by
            ext
            have hs : π.symm ⟨(π w.1 : ℕ), (π w.1).2⟩ = w.1 :=
              (Equiv.symm_apply_eq π).mpr rfl
            simp [OrderIso.apply_symm_apply]
          right_inv := fun i => by
            apply o.injective
            ext
            simp only [OrderIso.apply_symm_apply, Equiv.apply_symm_apply, Fin.val_mk] }
      have hf_lt (u v : W) : π u < π v ↔ f u < f v := by
        have h1 : (π u : ℕ) < (π v : ℕ) ↔
            (⟨(π u : ℕ), Finset.mem_image_of_mem _ u.2⟩ : S) <
              ⟨(π v : ℕ), Finset.mem_image_of_mem _ v.2⟩ := Iff.rfl
        rw [Fin.lt_def, h1, ← o.symm.lt_iff_lt]
        rfl
      have hsep_iff (τ : Equiv.Perm W) :
          permAct W τ π ∈ sepPerm X Y ↔
            ∀ x : X, (f (τ ⟨x.1, Finset.mem_union_left Y x.2⟩) : ℕ) < X.card := by
        simp only [sepPerm, mem_filter, mem_univ, true_and, permAct]
        constructor
        · intro h x
          have hlt : ∀ y : Y,
              f (τ ⟨x.1, Finset.mem_union_left Y x.2⟩) <
                f (τ ⟨y.1, Finset.mem_union_right X y.2⟩) := by
            intro y
            rw [← hf_lt]
            have hxW : x.1 ∈ W := Finset.mem_union_left Y x.2
            have hyW : y.1 ∈ W := Finset.mem_union_right X y.2
            simpa [hxW, hyW] using h x.1 x.2 y.1 y.2
          set k := f (τ ⟨x.1, Finset.mem_union_left Y x.2⟩)
          have hinj : Finset.univ.image
              (fun y : Y => f (τ ⟨y.1, Finset.mem_union_right X y.2⟩)) ⊆
                Finset.Ioi k := by
            intro i hi
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hi
            exact Finset.mem_Ioi.mpr (hlt y)
          have hcard_Ioi : Y.card ≤ (Finset.Ioi k).card := by
            calc Y.card = Fintype.card Y := (Fintype.card_coe Y).symm
              _ = (Finset.univ.image
                  (fun y : Y => f (τ ⟨y.1, Finset.mem_union_right X y.2⟩))).card := by
                symm
                refine Finset.card_image_of_injective _ fun y₁ y₂ hy => ?_
                have hτ' := congrArg (fun z : W => (z : Fin m)) (τ.injective (f.injective hy))
                exact Subtype.ext hτ'
              _ ≤ (Finset.Ioi k).card := Finset.card_le_card hinj
          have hIoi_card : (Finset.Ioi k).card = (X.card + Y.card - 1) - k.1 := by
            rw [Fin.card_Ioi]
          omega
        · intro h x hx y hy
          have hx' : (f (τ ⟨x, Finset.mem_union_left Y hx⟩) : ℕ) < X.card := h ⟨x, hx⟩
          have hy_ge : X.card ≤ (f (τ ⟨y, Finset.mem_union_right X hy⟩) : ℕ) := by
            by_contra hlt
            push Not at hlt
            set idx := f (τ ⟨y, Finset.mem_union_right X hy⟩)
            have himg : (Finset.univ.image
                (fun x' : X => (f (τ ⟨x'.1, Finset.mem_union_left Y x'.2⟩) : ℕ))) ⊆
                  Finset.range X.card := by
              intro r hr
              obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hr
              exact Finset.mem_range.mpr (h x')
            have hnot : (idx : ℕ) ∉ Finset.univ.image
                (fun x' : X => (f (τ ⟨x'.1, Finset.mem_union_left Y x'.2⟩) : ℕ)) := by
              intro hm
              obtain ⟨x', _, hx'eq⟩ := Finset.mem_image.mp hm
              have hτ := congrArg (fun z : W => (z : Fin m))
                (τ.injective (f.injective (Fin.ext hx'eq)))
              exact Finset.disjoint_left.mp hXY x'.2 (by simpa using hτ ▸ hy)
            have hcard_lt : (Finset.univ.image
                (fun x' : X => (f (τ ⟨x'.1, Finset.mem_union_left Y x'.2⟩) : ℕ))).card <
                  (Finset.range X.card).card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨himg, ?_⟩)
              intro heq
              rw [heq] at hnot
              exact hnot (Finset.mem_range.mpr hlt)
            have heq_card : (Finset.univ.image
                (fun x' : X => (f (τ ⟨x'.1, Finset.mem_union_left Y x'.2⟩) : ℕ))).card =
                  X.card := by
              rw [Finset.card_image_of_injective _ (fun x₁ x₂ hx => by
                have hτ := congrArg (fun z : W => (z : Fin m))
                  (τ.injective (f.injective (Fin.ext hx)))
                exact Subtype.ext hτ), Finset.card_univ, Fintype.card_coe]
            rw [heq_card, Finset.card_range] at hcard_lt
            exact lt_irrefl _ hcard_lt
          have hxW : x ∈ W := Finset.mem_union_left Y hx
          have hyW : y ∈ W := Finset.mem_union_right X hy
          simpa only [hxW, hyW, ↓reduceDIte, Equiv.coe_fn_mk] using
            (hf_lt _ _).mpr (Nat.lt_of_lt_of_le hx' hy_ge)
      have hXeq (τ : Equiv.Perm W) (hτ : permAct W τ π ∈ sepPerm X Y) (y : Y) :
          X.card ≤ (f (τ ⟨y.1, Finset.mem_union_right X y.2⟩) : ℕ) := by
        by_contra hlt
        push Not at hlt
        have hlt_lt : ∀ x : X, (f (τ ⟨x.1, Finset.mem_union_left Y x.2⟩) : ℕ) < X.card :=
          (hsep_iff τ).mp hτ
        have himg : (Finset.univ.image (fun x' : X =>
            (f (τ ⟨x'.1, Finset.mem_union_left Y x'.2⟩) : ℕ))) ⊆ Finset.range X.card := by
          intro r hr
          obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hr
          exact Finset.mem_range.mpr (hlt_lt x')
        have hnot : (f (τ ⟨y.1, Finset.mem_union_right X y.2⟩) : ℕ) ∉
            Finset.univ.image (fun x' : X =>
              (f (τ ⟨x'.1, Finset.mem_union_left Y x'.2⟩) : ℕ)) := by
          intro hm
          obtain ⟨x', _, hx'⟩ := Finset.mem_image.mp hm
          have hτ' := congrArg (fun z : W => (z : Fin m))
            (τ.injective (f.injective (Fin.ext hx')))
          exact Finset.disjoint_left.mp hXY x'.2 (by simpa using hτ' ▸ y.2)
        have hcard_lt : (Finset.univ.image (fun x' : X =>
            (f (τ ⟨x'.1, Finset.mem_union_left Y x'.2⟩) : ℕ))).card <
              (Finset.range X.card).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨himg, fun heq => ?_⟩)
          rw [heq] at hnot
          exact hnot (Finset.mem_range.mpr hlt)
        have heq_card : (Finset.univ.image (fun x' : X =>
            (f (τ ⟨x'.1, Finset.mem_union_left Y x'.2⟩) : ℕ))).card = X.card := by
          rw [Finset.card_image_of_injective _ (fun x₁ x₂ hx => by
            have hτ' := congrArg (fun z : W => (z : Fin m)) (τ.injective (f.injective (Fin.ext hx)))
            exact Subtype.ext hτ'), Finset.card_univ, Fintype.card_coe]
        rw [heq_card, Finset.card_range] at hcard_lt
        exact lt_irrefl _ hcard_lt
      rw [← Finset.card_filter]
      have hbij : (Finset.univ.filter fun τ : Equiv.Perm W =>
          permAct W τ π ∈ sepPerm X Y).card =
            Fintype.card (Equiv.Perm (Fin X.card) × Equiv.Perm (Fin Y.card)) := by
        refine Finset.card_bij
          (fun τ hτ =>
            (eX.symm.trans (Equiv.ofBijective
              (fun x : X =>
                (⟨(f (τ ⟨x.1, Finset.mem_union_left Y x.2⟩) : ℕ),
                  (hsep_iff τ).mp (Finset.mem_filter.mp hτ).2 x⟩ : Fin X.card))
              ((Fintype.bijective_iff_injective_and_card _).mpr
                ⟨fun x₁ x₂ hx => by
                  have hx' := congrArg (fun z : Fin X.card => (z : ℕ)) hx
                  have hτ' := congrArg (fun z : W => (z : Fin m))
                    (τ.injective (f.injective (Fin.ext hx')))
                  exact Subtype.ext hτ',
                  by simp⟩)),
             eY.symm.trans (Equiv.ofBijective
              (fun y : Y =>
                (⟨(f (τ ⟨y.1, Finset.mem_union_right X y.2⟩) : ℕ) - X.card, by
                  have hy_pos : 0 < Y.card := Finset.card_pos.mpr ⟨y.1, y.2⟩
                  have hlt := (f (τ ⟨y.1, Finset.mem_union_right X y.2⟩)).isLt
                  omega⟩ : Fin Y.card))
              ((Fintype.bijective_iff_injective_and_card _).mpr
                ⟨fun y₁ y₂ hy => by
                  have hy1 : X.card ≤ (f (τ ⟨y₁.1, Finset.mem_union_right X y₁.2⟩) : ℕ) :=
                    hXeq τ (Finset.mem_filter.mp hτ).2 y₁
                  have hy2 : X.card ≤ (f (τ ⟨y₂.1, Finset.mem_union_right X y₂.2⟩) : ℕ) :=
                    hXeq τ (Finset.mem_filter.mp hτ).2 y₂
                  have hval := congrArg (fun z : Fin Y.card => (z : ℕ)) hy
                  dsimp only at hval
                  have heq_nat :
                      (f (τ ⟨y₁.1, Finset.mem_union_right X y₁.2⟩) : ℕ) =
                        (f (τ ⟨y₂.1, Finset.mem_union_right X y₂.2⟩) : ℕ) := by omega
                  have hτ' := congrArg (fun z : W => (z : Fin m))
                    (τ.injective (f.injective (Fin.ext heq_nat)))
                  exact Subtype.ext hτ',
                  by simp⟩))))
          (fun _ _ => Finset.mem_univ _)
          (fun τ₁ hτ₁ τ₂ hτ₂ h => by
            have h1 := congrArg Prod.fst h
            have h2 := congrArg Prod.snd h
            ext w
            by_cases hw : w.1 ∈ X
            · have hx := congrArg (fun (p' : Equiv.Perm (Fin X.card)) =>
                (p' (eX ⟨w.1, hw⟩) : ℕ)) h1
              simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply] at hx
              have heq_f := congrArg (fun z : W => (z : Fin m)) (f.injective (Fin.ext hx))
              simpa using congrArg Fin.val heq_f
            · have hy : w.1 ∈ Y := by
                rcases Finset.mem_union.mp w.2 with hx | hy
                · exact absurd hx hw
                · exact hy
              have hy' := congrArg (fun (p' : Equiv.Perm (Fin Y.card)) =>
                (p' (eY ⟨w.1, hy⟩) : ℕ)) h2
              simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.ofBijective_apply] at hy'
              have hy1 := hXeq τ₁ (Finset.mem_filter.mp hτ₁).2 ⟨w.1, hy⟩
              have hy2 := hXeq τ₂ (Finset.mem_filter.mp hτ₂).2 ⟨w.1, hy⟩
              dsimp only at hy1 hy2
              have heq_nat : (f (τ₁ ⟨w.1, Finset.mem_union_right X hy⟩) : ℕ) =
                  (f (τ₂ ⟨w.1, Finset.mem_union_right X hy⟩) : ℕ) := by omega
              have heq_f := congrArg (fun z : W => (z : Fin m)) (f.injective (Fin.ext heq_nat))
              simpa using congrArg Fin.val heq_f)
          (fun p _ => by
            let g : W → Fin (X.card + Y.card) := fun w =>
              if hw : w.1 ∈ X then Fin.castAdd Y.card (p.1 (eX ⟨w.1, hw⟩))
              else Fin.natAdd X.card (p.2 (eY ⟨w.1, by
                rcases Finset.mem_union.mp w.2 with hx | hy
                · exact absurd hx hw
                · exact hy⟩))
            have hg_inj : Function.Injective g := by
              intro w₁ w₂ hw
              by_cases h1 : w₁.1 ∈ X <;> by_cases h2 : w₂.1 ∈ X
              · simp only [g, h1, h2, ↓reduceDIte] at hw
                have hp := congrArg (fun z : X => (z : Fin m))
                  (eX.injective (p.1.injective (Fin.castAdd_injective _ _ hw)))
                exact Subtype.ext hp
              · simp only [g, h1, h2, ↓reduceDIte] at hw
                have := congrArg Fin.val hw
                simp only [Fin.val_castAdd, Fin.val_natAdd] at this
                omega
              · simp only [g, h1, h2, ↓reduceDIte] at hw
                have := congrArg Fin.val hw
                simp only [Fin.val_castAdd, Fin.val_natAdd] at this
                omega
              · simp only [g, h1, h2, ↓reduceDIte] at hw
                have hp := congrArg (fun z : Y => (z : Fin m))
                  (eY.injective (p.2.injective (Fin.natAdd_injective _ _ hw)))
                exact Subtype.ext hp
            have hg_bij : Function.Bijective g :=
              (Fintype.bijective_iff_injective_and_card g).mpr
                ⟨hg_inj, by simp [Fintype.card_coe, hWcard]⟩
            let τ : Equiv.Perm W := (Equiv.ofBijective g hg_bij).trans f.symm
            have hfτ (w : W) : f (τ w) = g w := by
              simp [τ, Equiv.apply_symm_apply]
            have hτ_mem : permAct W τ π ∈ sepPerm X Y := by
              rw [hsep_iff]
              intro x
              rw [hfτ]
              simp [g, x.2]
            refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ_mem⟩, ?_⟩
            ext i
            · simp only [Equiv.trans_apply, Equiv.ofBijective_apply, hfτ, g,
                (eX.symm i).2, ↓reduceDIte, Fin.val_castAdd, Subtype.coe_eta,
                Equiv.apply_symm_apply]
            · have hnotX : (eY.symm i).1 ∉ X :=
                fun hx => Finset.disjoint_left.mp hXY hx (eY.symm i).2
              simp only [Equiv.trans_apply, Equiv.ofBijective_apply, hfτ, g, hnotX, ↓reduceDIte,
                Fin.val_natAdd, Nat.add_sub_cancel_left, Subtype.coe_eta,
                Equiv.apply_symm_apply])
      rw [hbij, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin,
        Fintype.card_fin]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      smul_eq_mul]
  rw [Finset.sum_comm] at hsum_left
  exact hsum_left.symm.trans hsum_right

private theorem bollobas_two_families_fin {m n : ℕ}
    (A B : Fin n → Finset (Fin m)) (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcross : ∀ i j, i ≠ j → ¬Disjoint (A i) (B j)) :
    ∑ i : Fin n, (1 : ℝ) / (((A i).card + (B i).card).choose (A i).card : ℝ) ≤ 1 := by
  classical
  have hdisj_sep : Pairwise fun i j => Disjoint (sepPerm (A i) (B i)) (sepPerm (A j) (B j)) :=
    fun i j hij => sepPerm_disjoint (hcross i j hij) (hcross j i hij.symm)
  have hsum_le :
      ∑ i : Fin n, (sepPerm (A i) (B i)).card ≤ m.factorial := by
    rw [← Finset.card_biUnion (fun i _ j _ hij => hdisj_sep hij)]
    calc (Finset.univ.biUnion fun i : Fin n => sepPerm (A i) (B i)).card
        ≤ (Finset.univ : Finset (Equiv.Perm (Fin m))).card := Finset.card_le_univ _
      _ = m.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hterm (i : Fin n) :
      ((sepPerm (A i) (B i)).card : ℝ) / (m.factorial : ℝ) =
        1 / (((A i).card + (B i).card).choose (A i).card : ℝ) := by
    have hfac := card_sepPerm_mul_factorial (hdisj i)
    have hle : (A i).card ≤ (A i).card + (B i).card := Nat.le_add_right _ _
    have hmul : ((A i).card + (B i).card).choose (A i).card *
        ((A i).card.factorial * (B i).card.factorial) =
        ((A i).card + (B i).card).factorial := by
      have h0 := Nat.choose_mul_factorial_mul_factorial hle
      rw [Nat.add_sub_cancel_left] at h0
      linarith
    have hpos_m : (0 : ℝ) < (m.factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpos_c : (0 : ℝ) < (((A i).card + (B i).card).choose (A i).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hle)
    have hprod_nat :
        ((A i).card + (B i).card).factorial *
          ((sepPerm (A i) (B i)).card * ((A i).card + (B i).card).choose (A i).card) =
        ((A i).card + (B i).card).factorial * m.factorial := by
      calc ((A i).card + (B i).card).factorial *
            ((sepPerm (A i) (B i)).card * ((A i).card + (B i).card).choose (A i).card)
          = (((A i).card + (B i).card).factorial * (sepPerm (A i) (B i)).card) *
              ((A i).card + (B i).card).choose (A i).card := by ring
        _ = (m.factorial * ((A i).card.factorial * (B i).card.factorial)) *
              ((A i).card + (B i).card).choose (A i).card := by rw [hfac]
        _ = m.factorial *
              (((A i).card + (B i).card).choose (A i).card *
                ((A i).card.factorial * (B i).card.factorial)) := by ring
        _ = ((A i).card + (B i).card).factorial * m.factorial := by
            rw [hmul, mul_comm]
    have hprodR :
        ((sepPerm (A i) (B i)).card : ℝ) * (((A i).card + (B i).card).choose (A i).card : ℝ) =
          (m.factorial : ℝ) := by
      have hcancel := Nat.mul_left_cancel (Nat.factorial_pos _) hprod_nat
      exact_mod_cast hcancel
    rw [div_eq_div_iff hpos_m.ne' hpos_c.ne']
    linarith
  have hdiv :
      ∑ i : Fin n, ((sepPerm (A i) (B i)).card : ℝ) / (m.factorial : ℝ) ≤ 1 := by
    rw [← Finset.sum_div, div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos _))]
    exact_mod_cast hsum_le
  simpa only [hterm] using hdiv

/-- **Bollobás's Two Families Theorem**: if `(A i, B i)` are `n` pairs of finite subsets of `U`
such that `A i` is disjoint from `B i` for every `i`, while `A i` meets `B j` for every `i ≠ j`,
then `∑ i, 1 / choose (|A i| + |B i|) |A i| ≤ 1`. -/
theorem bollobas_two_families {U : Type*} {n : ℕ}
    (A B : Fin n → Finset U) (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcross : ∀ i j, i ≠ j → ¬Disjoint (A i) (B j)) :
    ∑ i : Fin n, (1 : ℝ) / (((A i).card + (B i).card).choose (A i).card : ℝ) ≤ 1 := by
  classical
  let W : Finset U := Finset.univ.biUnion fun i => A i ∪ B i
  let eW : W ≃ Fin W.card := Fintype.equivFinOfCardEq (Fintype.card_coe W)
  let emb : W → Fin W.card := fun w => eW w
  have hemb_inj : Function.Injective emb := eW.injective
  let A' : Fin n → Finset (Fin W.card) := fun i =>
    ((A i).subtype (· ∈ W)).image emb
  let B' : Fin n → Finset (Fin W.card) := fun i =>
    ((B i).subtype (· ∈ W)).image emb
  have hAcard (i : Fin n) : (A' i).card = (A i).card := by
    rw [Finset.card_image_of_injective _ hemb_inj]
    refine Finset.card_bij (fun x _ => x.1) (fun x hx => Finset.mem_subtype.mp hx)
      (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ?_)
    have huW : u ∈ W := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hu⟩
    exact ⟨⟨u, huW⟩, Finset.mem_subtype.mpr hu, rfl⟩
  have hBcard (i : Fin n) : (B' i).card = (B i).card := by
    rw [Finset.card_image_of_injective _ hemb_inj]
    refine Finset.card_bij (fun x _ => x.1) (fun x hx => Finset.mem_subtype.mp hx)
      (fun _ _ _ _ h => Subtype.ext h) (fun u hu => ?_)
    have huW : u ∈ W := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hu⟩
    exact ⟨⟨u, huW⟩, Finset.mem_subtype.mpr hu, rfl⟩
  have hdisj' : ∀ i, Disjoint (A' i) (B' i) := by
    intro i
    rw [Finset.disjoint_left]
    intro k hkA hkB
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hkA
    obtain ⟨y, hyB, hyx⟩ := Finset.mem_image.mp hkB
    have hxy := hemb_inj hyx
    rw [hxy] at hyB
    exact Finset.disjoint_left.mp (hdisj i) (Finset.mem_subtype.mp hxA)
      (Finset.mem_subtype.mp hyB)
  have hcross' : ∀ i j, i ≠ j → ¬Disjoint (A' i) (B' j) := by
    intro i j hij
    obtain ⟨u, huA, huB⟩ := Finset.not_disjoint_iff.mp (hcross i j hij)
    have huW : u ∈ W := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ huA⟩
    refine Finset.not_disjoint_iff.mpr ⟨emb ⟨u, huW⟩, ?_, ?_⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_subtype.mpr huA)
    · exact Finset.mem_image_of_mem _ (Finset.mem_subtype.mpr huB)
  have hbol := bollobas_two_families_fin A' B' hdisj' hcross'
  simpa only [hAcard, hBcard] using hbol

end Bollobas

section BinomialSqrtBound

private theorem exp_two_sqrt_sub_one_ge {t : ℝ} (ht : 1 ≤ t) :
    1 + t ≤ Real.exp (2 * Real.sqrt t - 1) := by
  have hy : 0 ≤ 2 * Real.sqrt t - 1 := by
    have hsq : 1 ≤ Real.sqrt t := by simpa using Real.sqrt_le_sqrt ht
    linarith
  have hexp := Real.sum_le_exp_of_nonneg hy 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hexp
  have hsq : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt (by linarith)
  have hpoly : 1 + t ≤ 1 + (2 * Real.sqrt t - 1) + (2 * Real.sqrt t - 1) ^ 2 / 2 := by
    have hcalc : 1 + (2 * Real.sqrt t - 1) + (2 * Real.sqrt t - 1) ^ 2 / 2 =
        2 * (Real.sqrt t) ^ 2 + 1 / 2 := by ring
    rw [hcalc, hsq]
    linarith
  exact hpoly.trans hexp

/-- For all natural numbers `a, b`, `((a + b).choose a : ℝ) ≤ Real.exp (2 * Real.sqrt (a * b))`. -/
theorem choose_add_le_exp_two_sqrt (a b : ℕ) :
    (((a + b).choose a : ℕ) : ℝ) ≤ Real.exp (2 * Real.sqrt ((a : ℝ) * b)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  wlog hab : a ≤ b generalizing a b
  · have hba : b ≤ a := le_of_not_ge hab
    have h := this b a hb ha hba
    rw [Nat.add_comm b a] at h
    have hch : (a + b).choose b = (a + b).choose a := by
      have hs := Nat.choose_symm (Nat.le_add_right a b)
      rw [Nat.add_sub_cancel_left] at hs
      exact hs
    rw [hch] at h
    simpa [mul_comm] using h
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have ht : (1 : ℝ) ≤ (b : ℝ) / a := (one_le_div haR).mpr (by exact_mod_cast hab)
  set u : ℝ := (a : ℝ) / b
  have hu : 0 < u := div_pos haR hbR
  have hbinom : (((a + b).choose a : ℕ) : ℝ) * u ^ a ≤ (1 + u) ^ (a + b) := by
    have hsum := add_pow u (1 : ℝ) (a + b)
    have hterm' := Finset.single_le_sum
      (s := Finset.range (a + b + 1))
      (f := fun m => u ^ m * (1 : ℝ) ^ (a + b - m) * (((a + b).choose m : ℕ) : ℝ))
      (fun m _ => by positivity) (Finset.mem_range.mpr (by omega)) (a := a)
    simp only [one_pow, mul_one] at hterm'
    calc (((a + b).choose a : ℕ) : ℝ) * u ^ a
        = u ^ a * (((a + b).choose a : ℕ) : ℝ) := mul_comm _ _
      _ ≤ ∑ m ∈ Finset.range (a + b + 1),
            u ^ m * (1 : ℝ) ^ (a + b - m) * (((a + b).choose m : ℕ) : ℝ) := by
          simpa [one_pow, mul_one] using hterm'
      _ = (u + 1) ^ (a + b) := hsum.symm
      _ = (1 + u) ^ (a + b) := by ring
  have h1 : (1 + u) ^ b ≤ Real.exp (a : ℝ) := by
    have hle : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    calc (1 + u) ^ b ≤ (Real.exp u) ^ b := pow_le_pow_left₀ (by positivity) hle b
      _ = Real.exp (b * u) := by rw [← Real.exp_nat_mul, mul_comm]
      _ = Real.exp (a : ℝ) := by congr 1; simp [u]; field_simp [hbR.ne']
  have h2 : Real.exp 1 * (1 + u⁻¹) ≤ Real.exp (2 * Real.sqrt ((b : ℝ) / a)) := by
    have hle := exp_two_sqrt_sub_one_ge ht
    have hinv : u⁻¹ = (b : ℝ) / a := by simp [u]
    rw [hinv]
    calc Real.exp 1 * (1 + (b : ℝ) / a)
        ≤ Real.exp 1 * Real.exp (2 * Real.sqrt ((b : ℝ) / a) - 1) := by gcongr
      _ = Real.exp (1 + (2 * Real.sqrt ((b : ℝ) / a) - 1)) := (Real.exp_add _ _).symm
      _ = Real.exp (2 * Real.sqrt ((b : ℝ) / a)) := by ring_nf
  have hpow : (Real.exp 1 * (1 + u⁻¹)) ^ a ≤ Real.exp (2 * Real.sqrt ((a : ℝ) * b)) := by
    calc (Real.exp 1 * (1 + u⁻¹)) ^ a
        ≤ (Real.exp (2 * Real.sqrt ((b : ℝ) / a))) ^ a :=
          pow_le_pow_left₀ (by positivity) h2 a
      _ = Real.exp ((a : ℝ) * (2 * Real.sqrt ((b : ℝ) / a))) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (2 * Real.sqrt ((a : ℝ) * b)) := by
          congr 1
          have hsqrt : (a : ℝ) * Real.sqrt ((b : ℝ) / a) = Real.sqrt ((a : ℝ) * b) := by
            calc (a : ℝ) * Real.sqrt ((b : ℝ) / a)
                = Real.sqrt ((a : ℝ) ^ 2) * Real.sqrt ((b : ℝ) / a) := by
                  rw [Real.sqrt_sq haR.le]
              _ = Real.sqrt ((a : ℝ) ^ 2 * ((b : ℝ) / a)) :=
                  (Real.sqrt_mul (sq_nonneg _) _).symm
              _ = Real.sqrt ((a : ℝ) * b) := by
                  congr 1
                  field_simp [haR.ne']
          linarith
  have hsplit : (1 + u) ^ (a + b) / u ^ a = (1 + u) ^ b * (1 + u⁻¹) ^ a := by
    have hfac : (1 + u) / u = 1 + u⁻¹ := by
      rw [add_div, div_self hu.ne', one_div, add_comm]
    rw [pow_add, mul_comm ((1 + u) ^ a), mul_div_assoc, ← div_pow, hfac]
  calc (((a + b).choose a : ℕ) : ℝ)
      ≤ (1 + u) ^ (a + b) / u ^ a := (le_div_iff₀ (pow_pos hu a)).mpr hbinom
    _ = (1 + u) ^ b * (1 + u⁻¹) ^ a := hsplit
    _ ≤ Real.exp (a : ℝ) * (1 + u⁻¹) ^ a := by gcongr
    _ = (Real.exp 1 * (1 + u⁻¹)) ^ a := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_one]
    _ ≤ Real.exp (2 * Real.sqrt ((a : ℝ) * b)) := hpow

/-- Corollary of Bollobás's theorem: if `(A i, B i)` are `n` cross-disjoint pairs of sizes
`|A i| ≤ kx` and `|B i| ≤ ky`, then `Real.log n / 2 ≤ Real.sqrt (kx * ky)`. -/
theorem half_log_le_sqrt_of_bollobas {U : Type*} {n : ℕ}
    (hn : 0 < n) (A B : Fin n → Finset U) (hdisj : ∀ i, Disjoint (A i) (B i))
    (hcross : ∀ i j, i ≠ j → ¬Disjoint (A i) (B j))
    {kx ky : ℕ} (hkx : ∀ i, (A i).card ≤ kx) (hky : ∀ i, (B i).card ≤ ky) :
    Real.log n / 2 ≤ Real.sqrt ((kx : ℝ) * ky) := by
  have hbol := bollobas_two_families A B hdisj hcross
  have hterm (i : Fin n) :
      Real.exp (-(2 * Real.sqrt ((kx : ℝ) * ky))) ≤
        1 / (((A i).card + (B i).card).choose (A i).card : ℝ) := by
    have hcpos : (0 : ℝ) < (((A i).card + (B i).card).choose (A i).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))
    have hle : (((A i).card + (B i).card).choose (A i).card : ℝ) ≤
        Real.exp (2 * Real.sqrt ((kx : ℝ) * ky)) := by
      refine (choose_add_le_exp_two_sqrt (A i).card (B i).card).trans ?_
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two)
      gcongr
      · exact hkx i
      · exact hky i
    rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) hcpos]
    exact hle
  have hsum : (n : ℝ) * Real.exp (-(2 * Real.sqrt ((kx : ℝ) * ky))) ≤ 1 := by
    calc (n : ℝ) * Real.exp (-(2 * Real.sqrt ((kx : ℝ) * ky)))
        = ∑ _i : Fin n, Real.exp (-(2 * Real.sqrt ((kx : ℝ) * ky))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin n, 1 / (((A i).card + (B i).card).choose (A i).card : ℝ) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ ≤ 1 := hbol
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_le : (n : ℝ) ≤ Real.exp (2 * Real.sqrt ((kx : ℝ) * ky)) := by
    rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hsum
  have hlog : Real.log n ≤ 2 * Real.sqrt ((kx : ℝ) * ky) := by
    simpa only [Real.log_exp] using Real.log_le_log hnR hn_le
  linarith

end BinomialSqrtBound

end Papers.lipics_itcs_2023_89
