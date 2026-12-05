module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Fox, Isaac Goldbring, Bradd Hart,
   "Locally universal C*-algebras with computable presentations", arXiv:2303.02301,
   https://arxiv.org/abs/2303.02301, DOI: https://doi.org/10.1016/j.jfa.2024.110652. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2303_02301.WeakStability

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Corollary 6: Closure of Computable Weak Stability under Direct Sums

This module formalizes `directSumFiniteCEPresentation`, `equivDirectSum`, and Corollary 6
(`\\label{directsum}`, `main.tex:380–399`) of Fox, Goldbring, and Hart (`arXiv:2303.02301`).
-/

public section

namespace Papers.arxiv_2303_02301

open Filter Topology PaperLib PaperLib.CStarAlgebra

section DirectSumCorollary6

/-- Relations list for `A₁† ⊕ A₂†` (`main.tex:391–392`). -/
def directSumRelsList {l₁ m₁ l₂ m₂ : ℕ} (P₁ : FiniteCEPresentation l₁ m₁)
    (P₂ : FiniteCEPresentation l₂ m₂) : List (RatStarPoly (Fin (l₁ + l₂ + 2))) :=
  let inl₁ (k : Fin l₁) : Fin (l₁ + l₂ + 2) := ⟨k.val, by omega⟩
  let inl₂ (k : Fin l₂) : Fin (l₁ + l₂ + 2) := ⟨l₁ + k.val, by omega⟩
  let p₁ : Fin (l₁ + l₂ + 2) := ⟨l₁ + l₂, by omega⟩
  let p₂ : Fin (l₁ + l₂ + 2) := ⟨l₁ + l₂ + 1, by omega⟩
  let vp₁ := RatStarPoly.var p₁
  let vp₂ := RatStarPoly.var p₂
  [RatStarPoly.sub vp₁ (RatStarPoly.starVar p₁),
   RatStarPoly.sub vp₁ (RatStarPoly.mul vp₁ vp₁),
   RatStarPoly.sub vp₂ (RatStarPoly.starVar p₂),
   RatStarPoly.sub vp₂ (RatStarPoly.mul vp₂ vp₂),
   RatStarPoly.sub (RatStarPoly.add vp₁ vp₂) (RatStarPoly.one _)] ++
  ((List.finRange l₁).flatMap fun k ↦
    let vx := RatStarPoly.var (inl₁ k)
    [RatStarPoly.sub (RatStarPoly.mul vp₁ vx) vx,
     RatStarPoly.sub (RatStarPoly.mul vx vp₁) vx]) ++
  ((List.finRange l₂).flatMap fun k ↦
    let vx := RatStarPoly.var (inl₂ k)
    [RatStarPoly.sub (RatStarPoly.mul vp₂ vx) vx,
     RatStarPoly.sub (RatStarPoly.mul vx vp₂) vx]) ++
  ((List.finRange m₁).map fun i ↦
    RatStarPoly.relativizeToCorner vp₁ ((P₁.rels i).mapVars inl₁)) ++
  ((List.finRange m₂).map fun i ↦
    RatStarPoly.relativizeToCorner vp₂ ((P₂.rels i).mapVars inl₂))

/-- Standard finitely c.e. presentation `A₁† ⊕ A₂†` of the direct sum of two finitely c.e.
presentations (`main.tex:380, 391–392`). -/
def directSumFiniteCEPresentation {l₁ m₁ l₂ m₂ : ℕ} (P₁ : FiniteCEPresentation l₁ m₁)
    (P₂ : FiniteCEPresentation l₂ m₂) :
    FiniteCEPresentation (l₁ + l₂ + 2) (directSumRelsList P₁ P₂).length where
  rels idx := (directSumRelsList P₁ P₂)[idx]
  bounds idx :=
    if h₁ : idx.val < l₁ then P₁.bounds ⟨idx.val, h₁⟩
    else if h₂ : idx.val < l₁ + l₂ then P₂.bounds ⟨idx.val - l₁, by omega⟩
    else ⟨1, 0⟩

private lemma forall_directSumRelsList_iff {l₁ m₁ l₂ m₂ : ℕ}
    (P₁ : FiniteCEPresentation l₁ m₁) (P₂ : FiniteCEPresentation l₂ m₂)
    (Q : RatStarPoly (Fin (l₁ + l₂ + 2)) → Prop) :
    (∀ idx : Fin (directSumRelsList P₁ P₂).length, Q ((directSumRelsList P₁ P₂)[idx])) ↔
      ∀ r ∈ directSumRelsList P₁ P₂, Q r := by
  constructor
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    exact h ⟨i, hi⟩
  · intro h idx
    exact h _ (List.getElem_mem idx.isLt)

/-- Canonical unital `⋆`-isomorphism `(directSumFiniteCEPresentation P₁ P₂).Algebra ≃⋆ₐ[ℂ]
P₁.Algebra × P₂.Algebra`. -/
noncomputable def equivDirectSum {l₁ m₁ l₂ m₂ : ℕ} (P₁ : FiniteCEPresentation l₁ m₁)
    (P₂ : FiniteCEPresentation l₂ m₂) :
    (directSumFiniteCEPresentation P₁ P₂).Algebra ≃⋆ₐ[ℂ] (P₁.Algebra × P₂.Algebra) := by
  let D := directSumFiniteCEPresentation P₁ P₂
  let inl₁ (k : Fin l₁) : Fin (l₁ + l₂ + 2) := ⟨k.val, by omega⟩
  let inl₂ (k : Fin l₂) : Fin (l₁ + l₂ + 2) := ⟨l₁ + k.val, by omega⟩
  let p₁ : Fin (l₁ + l₂ + 2) := ⟨l₁ + l₂, by omega⟩
  let p₂ : Fin (l₁ + l₂ + 2) := ⟨l₁ + l₂ + 1, by omega⟩
  let zProd : Fin (l₁ + l₂ + 2) → P₁.Algebra × P₂.Algebra := fun idx ↦
    if h₁ : idx.val < l₁ then (P₁.gen ⟨idx.val, h₁⟩, 0)
    else if h₂ : idx.val < l₁ + l₂ then (0, P₂.gen ⟨idx.val - l₁, by omega⟩)
    else if idx.val = l₁ + l₂ then (1, 0)
    else (0, 1)
  have hzProd_inl₁ : ∀ k : Fin l₁, zProd (inl₁ k) = (P₁.gen k, 0) :=
    fun k ↦ by dsimp [zProd, inl₁]; rw [dite_eq_left k.isLt]
  have hzProd_inl₂ : ∀ k : Fin l₂, zProd (inl₂ k) = (0, P₂.gen k) := fun k ↦ by
    dsimp [zProd, inl₂]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 2; ext; simp
  have hzProd_p₁ : zProd p₁ = (1, 0) := by
    dsimp [zProd, p₁]; rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left rfl]
  have hzProd_p₂ : zProd p₂ = (0, 1) := by
    dsimp [zProd, p₂]; rw [dite_eq_right (by omega), dite_eq_right (by omega),
      ite_eq_right (by omega)]
  let toProd : D.Algebra →⋆ₐ[ℂ] P₁.Algebra × P₂.Algebra :=
    D.lift zProd
      (fun idx ↦ by
        dsimp [zProd, D, directSumFiniteCEPresentation]
        by_cases h₁ : idx.val < l₁
        · rw [dite_eq_left h₁, dite_eq_left h₁, Prod.norm_def, norm_zero]
          exact max_le (P₁.norm_gen_le _) (P₁.bounds _).toReal_nonneg
        · rw [dite_eq_right h₁, dite_eq_right h₁]
          by_cases h₂ : idx.val < l₁ + l₂
          · rw [dite_eq_left h₂, dite_eq_left h₂, Prod.norm_def, norm_zero]
            exact max_le (P₂.bounds _).toReal_nonneg (P₂.norm_gen_le _)
          · rw [dite_eq_right h₂, dite_eq_right h₂]
            split_ifs <;> simp [Prod.norm_def,
              norm_isStarProjection_le_one_local
                (⟨IsIdempotentElem.one, IsSelfAdjoint.one P₁.Algebra⟩ :
                  IsStarProjection (1 : P₁.Algebra)),
              norm_isStarProjection_le_one_local
                (⟨IsIdempotentElem.one, IsSelfAdjoint.one P₂.Algebra⟩ :
                  IsStarProjection (1 : P₂.Algebra))])
      (by
        intro idx
        dsimp only [D, directSumFiniteCEPresentation]
        have hr : (directSumRelsList P₁ P₂)[idx] ∈ directSumRelsList P₁ P₂ :=
          List.getElem_mem idx.isLt
        generalize (directSumRelsList P₁ P₂)[idx] = r at hr ⊢
        unfold directSumRelsList at hr
        dsimp only at hr
        rcases List.mem_append.mp hr with h1234 | h5
        · rcases List.mem_append.mp h1234 with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
                rcases h1 with rfl | rfl | rfl | rfl | rfl
                · simp only [RatStarPoly.eval_sub, RatStarPoly.eval_var, RatStarPoly.eval_starVar]
                  change zProd p₁ - star (zProd p₁) = 0; rw [hzProd_p₁]; ext <;> simp
                · simp [hzProd_p₁, p₁]
                · simp only [RatStarPoly.eval_sub, RatStarPoly.eval_var, RatStarPoly.eval_starVar]
                  change zProd p₂ - star (zProd p₂) = 0; rw [hzProd_p₂]; ext <;> simp
                · simp [hzProd_p₂, p₂]
                · simp only [RatStarPoly.eval_sub, RatStarPoly.eval_add, RatStarPoly.eval_var,
                    RatStarPoly.eval_one]
                  change (zProd p₁ + zProd p₂) - 1 = 0; rw [hzProd_p₁, hzProd_p₂]; ext <;> simp
              · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h2
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
                rcases hk with rfl | rfl
                · simp [hzProd_p₁, hzProd_inl₁, p₁, inl₁]
                · simp [hzProd_p₁, hzProd_inl₁, p₁, inl₁]
            · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h3
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with rfl | rfl
              · simp [hzProd_p₂, hzProd_inl₂, p₂, inl₂]
              · simp [hzProd_p₂, hzProd_inl₂, p₂, inl₂]
          · rcases List.mem_map.mp h4 with ⟨i, _, rfl⟩
            have hp1_proj : IsStarProjection ((1, 0) : P₁.Algebra × P₂.Algebra) :=
              ⟨by ext <;> simp, by ext <;> simp⟩
            let c1 : Fin (l₁ + l₂ + 2) → Corner ((1, 0) : P₁.Algebra × P₂.Algebra) hp1_proj :=
              fun u ↦ Corner.compress (1, 0) hp1_proj (zProd u)
            have hc1_val : (fun u ↦ (c1 u).val) = fun u ↦ (1, 0) * zProd u * (1, 0) := rfl
            -- Notice on `inl₁` and `p₁`, `(c1 u).val = zProd u`!
            have heval_eq :
                (RatStarPoly.relativizeToCorner (RatStarPoly.var p₁)
                  ((P₁.rels i).mapVars inl₁)).eval zProd =
                (RatStarPoly.relativizeToCorner (RatStarPoly.var p₁)
                  ((P₁.rels i).mapVars inl₁)).eval (fun u ↦ (c1 u).val) := by
              have hrel_map :
                  RatStarPoly.relativizeToCorner (RatStarPoly.var p₁) ((P₁.rels i).mapVars inl₁) =
                  (RatStarPoly.relativizeToCorner (RatStarPoly.var (Sum.inr ()))
                    ((P₁.rels i).mapVars Sum.inl)).mapVars (Sum.elim inl₁ fun _ ↦ p₁) :=
                RatStarPoly.relativizeToCorner_var_mapVars_sum inl₁ p₁ (P₁.rels i)
              rw [hrel_map, RatStarPoly.eval_mapVars, RatStarPoly.eval_mapVars]
              congr 1; funext s; cases s with
              | inl k => simp [c1, hzProd_inl₁]
              | inr _ => simp [c1, hzProd_p₁]
            rw [heval_eq,
              RatStarPoly.eval_relativizeToCorner_eq_corner_val (1, 0) hp1_proj c1
                (RatStarPoly.var p₁) (by simp [c1, hzProd_p₁]),
              RatStarPoly.eval_mapVars]
            let fstCorner : Corner ((1, 0) : P₁.Algebra × P₂.Algebra) hp1_proj ≃⋆ₐ[ℂ] P₁.Algebra :=
              { toFun := fun x ↦ x.val.1
                invFun := fun a ↦ ⟨(a, 0), by ext <;> simp⟩
                left_inv := fun x ↦ by
                  apply Corner.ext
                  dsimp only
                  refine Prod.ext rfl ?_
                  have := congrArg Prod.snd x.prop
                  simpa using this
                right_inv := fun _ ↦ rfl
                map_mul' := fun _ _ ↦ rfl
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl
                map_star' := fun _ ↦ rfl }
            have hfst : fstCorner ((P₁.rels i).eval (c1 ∘ inl₁)) = 0 := by
              change fstCorner.toStarAlgHom ((P₁.rels i).eval (c1 ∘ inl₁)) = 0
              rw [RatStarPoly.map_eval]
              have hgen_eq : (fun k ↦ fstCorner.toStarAlgHom ((c1 ∘ inl₁) k)) = P₁.gen := by
                funext k; simp [fstCorner, c1, hzProd_inl₁]
              rw [hgen_eq]
              exact P₁.eval_rels_gen i
            have h0_c : (P₁.rels i).eval (c1 ∘ inl₁) = 0 :=
              fstCorner.injective (hfst.trans fstCorner.map_zero.symm)
            rw [h0_c]; rfl
        · rcases List.mem_map.mp h5 with ⟨i, _, rfl⟩
          have hp2_proj : IsStarProjection ((0, 1) : P₁.Algebra × P₂.Algebra) :=
            ⟨by ext <;> simp, by ext <;> simp⟩
          let c2 : Fin (l₁ + l₂ + 2) → Corner ((0, 1) : P₁.Algebra × P₂.Algebra) hp2_proj :=
            fun u ↦ Corner.compress (0, 1) hp2_proj (zProd u)
          have heval_eq :
              (RatStarPoly.relativizeToCorner (RatStarPoly.var p₂)
                ((P₂.rels i).mapVars inl₂)).eval zProd =
              (RatStarPoly.relativizeToCorner (RatStarPoly.var p₂)
                ((P₂.rels i).mapVars inl₂)).eval (fun u ↦ (c2 u).val) := by
            have hrel_map :
                RatStarPoly.relativizeToCorner (RatStarPoly.var p₂) ((P₂.rels i).mapVars inl₂) =
                (RatStarPoly.relativizeToCorner (RatStarPoly.var (Sum.inr ()))
                  ((P₂.rels i).mapVars Sum.inl)).mapVars (Sum.elim inl₂ fun _ ↦ p₂) :=
              RatStarPoly.relativizeToCorner_var_mapVars_sum inl₂ p₂ (P₂.rels i)
            rw [hrel_map, RatStarPoly.eval_mapVars, RatStarPoly.eval_mapVars]
            congr 1; funext s; cases s with
            | inl k => simp [c2, hzProd_inl₂]
            | inr _ => simp [c2, hzProd_p₂]
          rw [heval_eq,
            RatStarPoly.eval_relativizeToCorner_eq_corner_val (0, 1) hp2_proj c2
              (RatStarPoly.var p₂) (by simp [c2, hzProd_p₂]),
            RatStarPoly.eval_mapVars]
          let sndCorner : Corner ((0, 1) : P₁.Algebra × P₂.Algebra) hp2_proj ≃⋆ₐ[ℂ] P₂.Algebra :=
            { toFun := fun x ↦ x.val.2
              invFun := fun b ↦ ⟨(0, b), by ext <;> simp⟩
              left_inv := fun x ↦ by
                apply Corner.ext
                dsimp only
                refine Prod.ext ?_ rfl
                have := congrArg Prod.fst x.prop
                simpa using this
              right_inv := fun _ ↦ rfl
              map_mul' := fun _ _ ↦ rfl
              map_add' := fun _ _ ↦ rfl
              map_smul' := fun _ _ ↦ rfl
              map_star' := fun _ ↦ rfl }
          have hsnd : sndCorner ((P₂.rels i).eval (c2 ∘ inl₂)) = 0 := by
            change sndCorner.toStarAlgHom ((P₂.rels i).eval (c2 ∘ inl₂)) = 0
            rw [RatStarPoly.map_eval]
            have hgen_eq : (fun k ↦ sndCorner.toStarAlgHom ((c2 ∘ inl₂) k)) = P₂.gen := by
              funext k; simp [sndCorner, c2, hzProd_inl₂]
            rw [hgen_eq]
            exact P₂.eval_rels_gen i
          have h0_c : (P₂.rels i).eval (c2 ∘ inl₂) = 0 :=
            sndCorner.injective (hsnd.trans sndCorner.map_zero.symm)
          rw [h0_c]; rfl)
  -- Construct inverse `fromProd : P₁.Algebra × P₂.Algebra →⋆ₐ[ℂ] D.Algebra`:
  have hD_rel : ∀ r ∈ directSumRelsList P₁ P₂, r.eval D.gen = 0 :=
    (forall_directSumRelsList_iff P₁ P₂ (fun r ↦ r.eval D.gen = 0)).mp
      fun idx ↦ D.eval_rels_gen idx
  let q₁ : D.Algebra := D.gen p₁
  let q₂ : D.Algebra := D.gen p₂
  have hq₁_proj : IsStarProjection q₁ := by
    have h1 := hD_rel (RatStarPoly.sub (RatStarPoly.var p₁) (RatStarPoly.starVar p₁))
      (by dsimp [directSumRelsList, p₁]; simp)
    have h2 := hD_rel
      (RatStarPoly.sub (RatStarPoly.var p₁)
        (RatStarPoly.mul (RatStarPoly.var p₁) (RatStarPoly.var p₁)))
      (by dsimp [directSumRelsList, p₁]; simp)
    simp only [RatStarPoly.eval_sub, RatStarPoly.eval_var, RatStarPoly.eval_starVar,
      RatStarPoly.eval_mul] at h1 h2
    exact ⟨(sub_eq_zero.mp h2).symm, (sub_eq_zero.mp h1).symm⟩
  have hq₁₂_sum : q₁ + q₂ = 1 := by
    have h := hD_rel
      (RatStarPoly.sub (RatStarPoly.add (RatStarPoly.var p₁) (RatStarPoly.var p₂))
        (RatStarPoly.one _))
      (by dsimp [directSumRelsList, p₁, p₂]; simp)
    simp only [RatStarPoly.eval_sub, RatStarPoly.eval_add, RatStarPoly.eval_var,
      RatStarPoly.eval_one] at h
    exact sub_eq_zero.mp h
  have hq₂_eq : q₂ = 1 - q₁ := eq_sub_of_add_eq' hq₁₂_sum
  have hq₂_proj : IsStarProjection q₂ := hq₂_eq ▸ isStarProjection_one_sub_local hq₁_proj
  have hq₁₂_orth : q₁ * q₂ = 0 ∧ q₂ * q₁ = 0 := by
    rw [hq₂_eq]
    exact ⟨by rw [mul_sub, mul_one, hq₁_proj.isIdempotentElem.eq, sub_self],
      by rw [sub_mul, one_mul, hq₁_proj.isIdempotentElem.eq, sub_self]⟩
  have hx₁_prop : ∀ k : Fin l₁, q₁ * D.gen (inl₁ k) * q₁ = D.gen (inl₁ k) := by
    intro k
    have hl := hD_rel
      (RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.var p₁) (RatStarPoly.var (inl₁ k)))
      (RatStarPoly.var (inl₁ k)))
      (by
        unfold directSumRelsList; dsimp only [p₁, inl₁]
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩))))
        exact List.mem_cons_self)
    have hr := hD_rel
      (RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.var (inl₁ k)) (RatStarPoly.var p₁))
      (RatStarPoly.var (inl₁ k)))
      (by
        unfold directSumRelsList; dsimp only [p₁, inl₁]
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩))))
        exact List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_var] at hl hr
    rw [sub_eq_zero.mp hl, sub_eq_zero.mp hr]
  have hx₂_prop : ∀ k : Fin l₂, q₂ * D.gen (inl₂ k) * q₂ = D.gen (inl₂ k) := by
    intro k
    have hl := hD_rel
      (RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.var p₂) (RatStarPoly.var (inl₂ k)))
      (RatStarPoly.var (inl₂ k)))
      (by
        unfold directSumRelsList; dsimp only [p₂, inl₂]
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩)))
        exact List.mem_cons_self)
    have hr := hD_rel
      (RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.var (inl₂ k)) (RatStarPoly.var p₂))
      (RatStarPoly.var (inl₂ k)))
      (by
        unfold directSumRelsList; dsimp only [p₂, inl₂]
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩)))
        exact List.mem_cons_of_mem _ List.mem_cons_self)
    simp only [RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_var] at hl hr
    rw [sub_eq_zero.mp hl, sub_eq_zero.mp hr]
  let w₁ (k : Fin l₁) : Corner q₁ hq₁_proj := ⟨D.gen (inl₁ k), hx₁_prop k⟩
  let w₂ (k : Fin l₂) : Corner q₂ hq₂_proj := ⟨D.gen (inl₂ k), hx₂_prop k⟩
  let φ₁ : P₁.Algebra →⋆ₐ[ℂ] Corner q₁ hq₁_proj :=
    P₁.lift w₁
      (fun k ↦ by
        change ‖D.gen (inl₁ k)‖ ≤ (P₁.bounds k).toReal
        have hb := D.norm_gen_le (inl₁ k)
        dsimp [D, directSumFiniteCEPresentation, inl₁] at hb ⊢
        rwa [dite_eq_left k.isLt] at hb)
      (fun i ↦ by
        apply Corner.ext
        change ((P₁.rels i).eval w₁).val = 0
        let cAll : Fin (l₁ + l₂ + 2) → Corner q₁ hq₁_proj := fun u ↦
          Corner.compress q₁ hq₁_proj (D.gen u)
        have hw₁_eq : cAll ∘ inl₁ = w₁ := by
          funext k; apply Corner.ext; exact hx₁_prop k
        rw [← hw₁_eq, ← RatStarPoly.eval_mapVars,
          ← RatStarPoly.eval_relativizeToCorner_eq_corner_val q₁ hq₁_proj cAll
            (RatStarPoly.var p₁) (by simp [cAll, q₁, hq₁_proj.isIdempotentElem.eq])]
        have heval_eq :
            (RatStarPoly.relativizeToCorner (RatStarPoly.var p₁)
              ((P₁.rels i).mapVars inl₁)).eval (fun u ↦ (cAll u).val) =
            (RatStarPoly.relativizeToCorner (RatStarPoly.var p₁)
              ((P₁.rels i).mapVars inl₁)).eval D.gen := by
          have hrel_map :
              RatStarPoly.relativizeToCorner (RatStarPoly.var p₁) ((P₁.rels i).mapVars inl₁) =
              (RatStarPoly.relativizeToCorner (RatStarPoly.var (Sum.inr ()))
                ((P₁.rels i).mapVars Sum.inl)).mapVars (Sum.elim inl₁ fun _ ↦ p₁) :=
            RatStarPoly.relativizeToCorner_var_mapVars_sum inl₁ p₁ (P₁.rels i)
          rw [hrel_map, RatStarPoly.eval_mapVars, RatStarPoly.eval_mapVars]
          congr 1; funext s; cases s with
          | inl k => exact hx₁_prop k
          | inr _ =>
            dsimp [cAll]
            rw [Corner.val_compress]
            dsimp [q₁]
            rw [hq₁_proj.isIdempotentElem.eq, hq₁_proj.isIdempotentElem.eq]
        rw [heval_eq]
        exact hD_rel _ (by
          unfold directSumRelsList; dsimp only [p₁, inl₁]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_map_of_mem (List.mem_finRange i)))))
  let φ₂ : P₂.Algebra →⋆ₐ[ℂ] Corner q₂ hq₂_proj :=
    P₂.lift w₂
      (fun k ↦ by
        change ‖D.gen (inl₂ k)‖ ≤ (P₂.bounds k).toReal
        have hb := D.norm_gen_le (inl₂ k)
        have hk_sub : (⟨l₁ + k.val - l₁, by omega⟩ : Fin l₂) = k := by ext; simp
        dsimp [D, directSumFiniteCEPresentation, inl₂] at hb ⊢
        rwa [dite_eq_right (by omega), dite_eq_left (by omega), hk_sub] at hb)
      (fun i ↦ by
        apply Corner.ext
        change ((P₂.rels i).eval w₂).val = 0
        let cAll : Fin (l₁ + l₂ + 2) → Corner q₂ hq₂_proj := fun u ↦
          Corner.compress q₂ hq₂_proj (D.gen u)
        have hw₂_eq : cAll ∘ inl₂ = w₂ := by
          funext k; apply Corner.ext; exact hx₂_prop k
        rw [← hw₂_eq, ← RatStarPoly.eval_mapVars,
          ← RatStarPoly.eval_relativizeToCorner_eq_corner_val q₂ hq₂_proj cAll
            (RatStarPoly.var p₂) (by simp [cAll, q₂, hq₂_proj.isIdempotentElem.eq])]
        have heval_eq :
            (RatStarPoly.relativizeToCorner (RatStarPoly.var p₂)
              ((P₂.rels i).mapVars inl₂)).eval (fun u ↦ (cAll u).val) =
            (RatStarPoly.relativizeToCorner (RatStarPoly.var p₂)
              ((P₂.rels i).mapVars inl₂)).eval D.gen := by
          have hrel_map :
              RatStarPoly.relativizeToCorner (RatStarPoly.var p₂) ((P₂.rels i).mapVars inl₂) =
              (RatStarPoly.relativizeToCorner (RatStarPoly.var (Sum.inr ()))
                ((P₂.rels i).mapVars Sum.inl)).mapVars (Sum.elim inl₂ fun _ ↦ p₂) :=
            RatStarPoly.relativizeToCorner_var_mapVars_sum inl₂ p₂ (P₂.rels i)
          rw [hrel_map, RatStarPoly.eval_mapVars, RatStarPoly.eval_mapVars]
          congr 1; funext s; cases s with
          | inl k => exact hx₂_prop k
          | inr _ =>
            dsimp [cAll]
            rw [Corner.val_compress]
            dsimp [q₂]
            rw [hq₂_proj.isIdempotentElem.eq, hq₂_proj.isIdempotentElem.eq]
        rw [heval_eq]
        exact hD_rel _ (by
          unfold directSumRelsList; dsimp only [p₂, inl₂]
          exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i))))
  let fromProd : P₁.Algebra × P₂.Algebra →⋆ₐ[ℂ] D.Algebra :=
    { toFun := fun ab ↦ (φ₁ ab.1).val + (φ₂ ab.2).val
      map_one' := by simp only [Prod.fst_one, Prod.snd_one, map_one, Corner.val_one]; exact hq₁₂_sum
      map_mul' := fun ab cd ↦ by
        have hcross1 : (φ₁ ab.1).val * (φ₂ cd.2).val = 0 := by
          rw [← Corner.mul_right (φ₁ ab.1), ← Corner.mul_left (φ₂ cd.2), mul_assoc,
            ← mul_assoc q₁ q₂, hq₁₂_orth.1, zero_mul, mul_zero]
        have hcross2 : (φ₂ ab.2).val * (φ₁ cd.1).val = 0 := by
          rw [← Corner.mul_right (φ₂ ab.2), ← Corner.mul_left (φ₁ cd.1), mul_assoc,
            ← mul_assoc q₂ q₁, hq₁₂_orth.2, zero_mul, mul_zero]
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Corner.val_mul]
        rw [add_mul, mul_add, mul_add, hcross1, hcross2, add_zero, zero_add]
      map_zero' := by simp
      map_add' := fun ab cd ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Corner.val_add]
        abel
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.fst_one, Prod.smul_snd,
          Prod.snd_one, map_smul, map_one, Corner.val_smul, Corner.val_one, ← smul_add, hq₁₂_sum]
      map_star' := fun ab ↦ by
        simp only [Prod.star_def, map_star, Corner.val_star, star_add] }
  have hleft : fromProd.comp toProd = StarAlgHom.id ℂ D.Algebra := by
    apply UniversalCStarAlgebra.hom_ext
    intro idx
    change fromProd (toProd (D.gen idx)) = D.gen idx
    have hto : toProd (D.gen idx) = zProd idx := D.lift_gen zProd _ _ idx
    rw [hto]
    dsimp [zProd]
    by_cases h₁ : idx.val < l₁
    · rw [dite_eq_left h₁]
      dsimp [fromProd]
      rw [map_zero, Corner.val_zero, add_zero, P₁.lift_gen]
    · rw [dite_eq_right h₁]
      by_cases h₂ : idx.val < l₁ + l₂
      · rw [dite_eq_left h₂]
        have hidx : inl₂ ⟨idx.val - l₁, by omega⟩ = idx := Fin.ext (by dsimp [inl₂]; omega)
        dsimp [fromProd]
        rw [map_zero, Corner.val_zero, zero_add, P₂.lift_gen]
        exact congrArg D.gen hidx
      · rw [dite_eq_right h₂]
        by_cases h₃ : idx.val = l₁ + l₂
        · rw [ite_eq_left h₃]
          have hidx : p₁ = idx := Fin.ext h₃.symm
          dsimp [fromProd]
          rw [map_one, map_zero, Corner.val_one, Corner.val_zero, add_zero]
          exact congrArg D.gen hidx
        · rw [ite_eq_right h₃]
          have hidx : p₂ = idx := Fin.ext (by have := idx.isLt; dsimp [p₂]; omega)
          dsimp [fromProd]
          rw [map_zero, map_one, Corner.val_zero, Corner.val_one, zero_add]
          exact congrArg D.gen hidx
  have hright : ∀ ab : P₁.Algebra × P₂.Algebra, toProd (fromProd ab) = ab := by
    let proj₁Corner : Corner q₁ hq₁_proj →⋆ₐ[ℂ] P₁.Algebra :=
      { toFun := fun u ↦ (toProd u.val).1
        map_one' := by
          change (toProd (1 : Corner q₁ hq₁_proj).val).1 = 1
          rw [Corner.val_one]; dsimp [q₁]; rw [D.lift_gen, hzProd_p₁]
        map_mul' := fun u v ↦ by
          change (toProd (u * v).val).1 = _; rw [Corner.val_mul, map_mul]; rfl
        map_zero' := by
          change (toProd (0 : Corner q₁ hq₁_proj).val).1 = 0
          rw [Corner.val_zero, map_zero]; rfl
        map_add' := fun u v ↦ by
          change (toProd (u + v).val).1 = _; rw [Corner.val_add, map_add]; rfl
        commutes' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
          change (toProd (c • (1 : Corner q₁ hq₁_proj)).val).1 = c • 1
          rw [Corner.val_smul, Corner.val_one, map_smul]; dsimp [q₁]
          rw [D.lift_gen, hzProd_p₁]
        map_star' := fun u ↦ by
          rw [Corner.val_star, map_star]; rfl }
    have hcomp₁ : proj₁Corner.comp φ₁ = StarAlgHom.id ℂ P₁.Algebra := by
      apply UniversalCStarAlgebra.hom_ext
      intro k
      change (toProd (φ₁ (P₁.gen k)).val).1 = P₁.gen k
      rw [P₁.lift_gen]
      change (toProd (D.gen (inl₁ k))).1 = P₁.gen k
      rw [D.lift_gen, hzProd_inl₁]
    have hto_φ₁ : ∀ a : P₁.Algebra, toProd (φ₁ a).val = (a, 0) := by
      intro a
      have h1 : (toProd (φ₁ a).val).1 = a := DFunLike.congr_fun hcomp₁ a
      have h2 : (toProd (φ₁ a).val).2 = 0 := by
        rw [← (φ₁ a).prop, map_mul, map_mul]
        have hp1_to : toProd q₁ = (1, 0) :=
          (D.lift_gen zProd _ _ p₁).trans hzProd_p₁
        rw [hp1_to]
        simp
      exact Prod.ext h1 h2
    let proj₂Corner : Corner q₂ hq₂_proj →⋆ₐ[ℂ] P₂.Algebra :=
      { toFun := fun u ↦ (toProd u.val).2
        map_one' := by
          change (toProd (1 : Corner q₂ hq₂_proj).val).2 = 1
          rw [Corner.val_one]; dsimp [q₂]; rw [D.lift_gen, hzProd_p₂]
        map_mul' := fun u v ↦ by
          change (toProd (u * v).val).2 = _; rw [Corner.val_mul, map_mul]; rfl
        map_zero' := by
          change (toProd (0 : Corner q₂ hq₂_proj).val).2 = 0
          rw [Corner.val_zero, map_zero]; rfl
        map_add' := fun u v ↦ by
          change (toProd (u + v).val).2 = _; rw [Corner.val_add, map_add]; rfl
        commutes' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
          change (toProd (c • (1 : Corner q₂ hq₂_proj)).val).2 = c • 1
          rw [Corner.val_smul, Corner.val_one, map_smul]; dsimp [q₂]
          rw [D.lift_gen, hzProd_p₂]
        map_star' := fun u ↦ by
          rw [Corner.val_star, map_star]; rfl }
    have hcomp₂ : proj₂Corner.comp φ₂ = StarAlgHom.id ℂ P₂.Algebra := by
      apply UniversalCStarAlgebra.hom_ext
      intro k
      change (toProd (φ₂ (P₂.gen k)).val).2 = P₂.gen k
      rw [P₂.lift_gen]
      change (toProd (D.gen (inl₂ k))).2 = P₂.gen k
      rw [D.lift_gen, hzProd_inl₂]
    have hto_φ₂ : ∀ b : P₂.Algebra, toProd (φ₂ b).val = (0, b) := by
      intro b
      have h2 : (toProd (φ₂ b).val).2 = b := DFunLike.congr_fun hcomp₂ b
      have h1 : (toProd (φ₂ b).val).1 = 0 := by
        rw [← (φ₂ b).prop, map_mul, map_mul]
        have hp2_to : toProd q₂ = (0, 1) :=
          (D.lift_gen zProd _ _ p₂).trans hzProd_p₂
        rw [hp2_to]
        simp
      exact Prod.ext h1 h2
    rintro ⟨a, b⟩
    dsimp [fromProd]
    rw [map_add, hto_φ₁ a, hto_φ₂ b]
    ext <;> simp
  exact
    { toProd with
      invFun := fromProd
      left_inv := fun x ↦ DFunLike.congr_fun hleft x
      right_inv := hright
      map_smul' := map_smul toProd }

/-- **Corollary 6** (`\label{directsum}`, `main.tex:380–399`): If `P₁` and `P₂` are computably
weakly stable finitely c.e. presentations, then so is `directSumFiniteCEPresentation P₁ P₂`. -/
theorem isComputablyWeaklyStable_directSum {l₁ m₁ l₂ m₂ : ℕ}
    {P₁ : FiniteCEPresentation l₁ m₁} {P₂ : FiniteCEPresentation l₂ m₂}
    (h₁ : IsComputablyWeaklyStable P₁) (h₂ : IsComputablyWeaklyStable P₂) :
    IsComputablyWeaklyStable (directSumFiniteCEPresentation P₁ P₂) := by
  obtain ⟨mod₁, hcomp₁, hspec₁⟩ := h₁
  obtain ⟨mod₂, hcomp₂, hspec₂⟩ := h₂
  let D := directSumFiniteCEPresentation P₁ P₂
  let inl₁ (k : Fin l₁) : Fin (l₁ + l₂ + 2) := ⟨k.val, by omega⟩
  let inl₂ (k : Fin l₂) : Fin (l₁ + l₂ + 2) := ⟨l₁ + k.val, by omega⟩
  let p₁ : Fin (l₁ + l₂ + 2) := ⟨l₁ + l₂, by omega⟩
  let p₂ : Fin (l₁ + l₂ + 2) := ⟨l₁ + l₂ + 1, by omega⟩
  let MD : ℕ := maxBoundNat D
  -- Pre-collect the relativized relation polynomials (lifted to `RatStarPoly ℕ`) for Lipschitz
  -- bounds:
  let rel₁Nat : List (RatStarPoly ℕ) :=
    (List.finRange m₁).map fun i ↦
      (RatStarPoly.relativizeToCorner (RatStarPoly.var p₁)
        ((P₁.rels i).mapVars inl₁)).mapVars Fin.val
  let rel₂Nat : List (RatStarPoly ℕ) :=
    (List.finRange m₂).map fun i ↦
      (RatStarPoly.relativizeToCorner (RatStarPoly.var p₂)
        ((P₂.rels i).mapVars inl₂)).mapVars Fin.val
  let dLip (n : ℕ) : ℕ :=
    let t₁ := mod₁ (n + 2) + 1
    let t₂ := mod₂ (n + 2) + 1
    let base := max (n + 2) (max t₁ t₂)
    let b₁ := rel₁Nat.foldr (fun p acc ↦ max (lipExponent MD p t₁) acc) base
    rel₂Nat.foldr (fun p acc ↦ max (lipExponent MD p t₂) acc) b₁
  have hcomp_dLip : _root_.Computable dLip := by
    have ht₁ : _root_.Computable (fun n : ℕ ↦ mod₁ (n + 2) + 1) :=
      Primrec.succ.to_comp.comp (hcomp₁.comp (Primrec.succ.comp Primrec.succ).to_comp)
    have ht₂ : _root_.Computable (fun n : ℕ ↦ mod₂ (n + 2) + 1) :=
      Primrec.succ.to_comp.comp (hcomp₂.comp (Primrec.succ.comp Primrec.succ).to_comp)
    have hbase : _root_.Computable (fun n : ℕ ↦
        max (n + 2) (max (mod₁ (n + 2) + 1) (mod₂ (n + 2) + 1))) :=
      Primrec.nat_max.to_comp.comp
        (Primrec.succ.comp Primrec.succ).to_comp
        (Primrec.nat_max.to_comp.comp ht₁ ht₂)
    have hb₁ : _root_.Computable (fun n : ℕ ↦
        rel₁Nat.foldr (fun p acc ↦ max (lipExponent MD p (mod₁ (n + 2) + 1)) acc)
          (max (n + 2) (max (mod₁ (n + 2) + 1) (mod₂ (n + 2) + 1)))) :=
      computable_list_foldr (_root_.Computable.const rel₁Nat) hbase
        (_root_.Computable.to₂ <|
          Primrec.nat_max.to_comp.comp
            (computable_lipExponent.comp
              (_root_.Computable.pair
                (_root_.Computable.pair (_root_.Computable.const MD)
                  (_root_.Computable.fst.comp _root_.Computable.snd))
                (ht₁.comp _root_.Computable.fst)))
            (_root_.Computable.snd.comp _root_.Computable.snd))
    exact computable_list_foldr (_root_.Computable.const rel₂Nat) hb₁
      (_root_.Computable.to₂ <|
        Primrec.nat_max.to_comp.comp
          (computable_lipExponent.comp
            (_root_.Computable.pair
              (_root_.Computable.pair (_root_.Computable.const MD)
                (_root_.Computable.fst.comp _root_.Computable.snd))
              (ht₂.comp _root_.Computable.fst)))
          (_root_.Computable.snd.comp _root_.Computable.snd))
  let eProj (n : ℕ) : ℕ := dLip n + MD + 5
  let modD (n : ℕ) : ℕ := 2 * eProj n + 5
  have hcomp_modD : _root_.Computable modD := by
    have he : _root_.Computable eProj :=
      (Primrec.nat_add.comp Primrec.id (Primrec.const (MD + 5))).to_comp.comp hcomp_dLip
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 5)).to_comp.comp he
  refine ⟨modD, hcomp_modD, fun n {B} _ z hrels hbounds ↦ ?_⟩
  have hrel_mem : ∀ r ∈ directSumRelsList P₁ P₂, ‖r.eval z‖ ≤ (2 : ℝ) ^ (-(modD n : ℤ)) :=
    (forall_directSumRelsList_iff P₁ P₂ (fun r ↦ ‖r.eval z‖ ≤ (2 : ℝ) ^ (-(modD n : ℤ)))).mp hrels
  let δ : ℝ := (2 : ℝ) ^ (-(modD n : ℤ))
  let η : ℝ := (2 : ℝ) ^ (-(eProj n : ℤ))
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := zpow_lt_one_of_neg₀ (by norm_num) (by dsimp [eProj]; omega)
  have hδ0 : 0 < δ := by positivity
  have hδ_le_η : δ ≤ η := twoPow_neg_sub_le (eProj n) (modD n) (by dsimp [modD]; omega)
  have hδ_apnp : δ < η ^ 2 / 8 := by
    dsimp [δ, η, modD]
    have hsq : ((2 : ℝ) ^ (-(eProj n : ℤ))) ^ 2 / 8 =
        (2 : ℝ) ^ (-((2 * eProj n + 3 : ℕ) : ℤ)) := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) := by norm_num
      rw [sq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), h8,
        ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      apply congrArg ((2 : ℝ) ^ ·); push_cast; omega
    rw [hsq]
    exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
  -- Perturb `z p₁` to `qB₁` and set `qB₂ := 1 - qB₁`:
  have hzp₁_le2 : ‖z p₁‖ ≤ 2 := by
    have hb := hbounds p₁
    have hbd_eq : (D.bounds p₁).toReal = 1 := by
      dsimp [D, directSumFiniteCEPresentation, p₁]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      simp
    rw [hbd_eq] at hb
    linarith [hη1]
  have hzp₁_sa : ‖z p₁ - star (z p₁)‖ ≤ δ := by
    have h := hrel_mem (RatStarPoly.sub (RatStarPoly.var p₁) (RatStarPoly.starVar p₁))
      (by dsimp [directSumRelsList, p₁]; simp)
    rwa [RatStarPoly.eval_sub, RatStarPoly.eval_var, RatStarPoly.eval_starVar] at h
  have hzp₁_idem : ‖z p₁ - (z p₁) ^ 2‖ ≤ δ := by
    have h := hrel_mem
      (RatStarPoly.sub (RatStarPoly.var p₁)
        (RatStarPoly.mul (RatStarPoly.var p₁) (RatStarPoly.var p₁)))
      (by dsimp [directSumRelsList, p₁]; simp)
    rwa [RatStarPoly.eval_sub, RatStarPoly.eval_var, RatStarPoly.eval_mul,
      RatStarPoly.eval_var, ← sq] at h
  obtain ⟨qB₁, hqB₁, hdist_q₁⟩ :=
    lemma_apnp hη0 hη1 hδ0 hδ_apnp (z p₁) hzp₁_le2 hzp₁_sa hzp₁_idem
  let qB₂ : B := 1 - qB₁
  have hqB₂ : IsStarProjection qB₂ := isStarProjection_one_sub_local hqB₁
  have hdist_q₂ : ‖z p₂ - qB₂‖ ≤ 2 * η := by
    have hsum12 : ‖(z p₁ + z p₂) - 1‖ ≤ δ := by
      have h := hrel_mem
        (RatStarPoly.sub (RatStarPoly.add (RatStarPoly.var p₁) (RatStarPoly.var p₂))
          (RatStarPoly.one _))
        (by dsimp [directSumRelsList, p₁, p₂]; simp)
      rwa [RatStarPoly.eval_sub, RatStarPoly.eval_add, RatStarPoly.eval_var,
        RatStarPoly.eval_var, RatStarPoly.eval_one] at h
    have hsplit : z p₂ - qB₂ = ((z p₁ + z p₂) - 1) - (z p₁ - qB₁) := by dsimp [qB₂]; abel
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by linarith [hdist_q₁.le])
  -- Compress `z (inl₁ k)` to `Corner qB₁ hqB₁` and `z (inl₂ k)` to `Corner qB₂ hqB₂`:
  let w₁ (k : Fin l₁) : Corner qB₁ hqB₁ := Corner.compress qB₁ hqB₁ (z (inl₁ k))
  let w₂ (k : Fin l₂) : Corner qB₂ hqB₂ := Corner.compress qB₂ hqB₂ (z (inl₂ k))
  let zTilde : Fin (l₁ + l₂ + 2) → B := fun idx ↦
    if h₁ : idx.val < l₁ then (w₁ ⟨idx.val, h₁⟩).val
    else if h₂ : idx.val < l₁ + l₂ then (w₂ ⟨idx.val - l₁, by omega⟩).val
    else if idx.val = l₁ + l₂ then qB₁
    else qB₂
  have hz_MD : ∀ idx, ‖z idx‖ ≤ (MD + 1 : ℝ) := fun idx ↦ by
    have h1 : δ ≤ 1 := hδ_le_η.trans hη1.le
    exact (hbounds idx).trans ((add_le_add le_rfl h1).trans (bounds_add_one_le_maxBoundNat D idx))
  have hzTilde_MD : ∀ idx, ‖zTilde idx‖ ≤ (MD + 1 : ℝ) := fun idx ↦ by
    dsimp [zTilde]
    have hMD_ge1 : (1 : ℝ) ≤ (MD + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) MD]
    by_cases h₁ : idx.val < l₁
    · rw [dite_eq_left h₁]
      have hidx : inl₁ ⟨idx.val, h₁⟩ = idx := Fin.ext rfl
      calc
        ‖qB₁ * z (inl₁ ⟨idx.val, h₁⟩) * qB₁‖
            ≤ ‖qB₁‖ * ‖z idx‖ * ‖qB₁‖ := by
              rw [hidx]
              exact (norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * (MD + 1 : ℝ) * 1 :=
          mul_le_mul
            (mul_le_mul (norm_isStarProjection_le_one_local hqB₁) (hz_MD idx)
              (norm_nonneg _) zero_le_one)
            (norm_isStarProjection_le_one_local hqB₁) (norm_nonneg _) (by positivity)
        _ = (MD + 1 : ℝ) := by ring
    · rw [dite_eq_right h₁]
      by_cases h₂ : idx.val < l₁ + l₂
      · rw [dite_eq_left h₂]
        have hidx : inl₂ ⟨idx.val - l₁, by omega⟩ = idx := Fin.ext (by dsimp [inl₂]; omega)
        calc
          ‖qB₂ * z (inl₂ ⟨idx.val - l₁, by omega⟩) * qB₂‖
              ≤ ‖qB₂‖ * ‖z idx‖ * ‖qB₂‖ := by
                rw [hidx]
                exact (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * (MD + 1 : ℝ) * 1 :=
            mul_le_mul
              (mul_le_mul (norm_isStarProjection_le_one_local hqB₂) (hz_MD idx)
                (norm_nonneg _) zero_le_one)
              (norm_isStarProjection_le_one_local hqB₂) (norm_nonneg _) (by positivity)
          _ = (MD + 1 : ℝ) := by ring
      · rw [dite_eq_right h₂]
        split_ifs
        · exact (norm_isStarProjection_le_one_local hqB₁).trans hMD_ge1
        · exact (norm_isStarProjection_le_one_local hqB₂).trans hMD_ge1
  have hz_zTilde_diff : ∀ idx, ‖z idx - zTilde idx‖ ≤ (2 : ℝ) ^ (-(dLip n : ℤ)) := by
    intro idx
    have hcoeff_η : (6 * (MD + 1 : ℝ) + 6) * η ≤ (2 : ℝ) ^ (-(dLip n : ℤ)) := by
      have hMD_pow : 6 * (MD + 1 : ℝ) + 6 ≤ (2 : ℝ) ^ (MD + 5) := by
        clear * -
        induction MD with
        | zero => norm_num
        | succ m ihm =>
          push_cast at ihm ⊢
          rw [show m + 1 + 5 = (m + 5) + 1 by omega, pow_succ]
          linarith
      dsimp [η, eProj]
      calc
        (6 * (MD + 1 : ℝ) + 6) * (2 : ℝ) ^ (-((dLip n + MD + 5 : ℕ) : ℤ))
            ≤ (2 : ℝ) ^ (MD + 5) * (2 : ℝ) ^ (-((dLip n + MD + 5 : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_right hMD_pow (by positivity)
        _ = (2 : ℝ) ^ (-(dLip n : ℤ)) := by
          rw [← zpow_natCast (2 : ℝ) (MD + 5), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          apply congrArg ((2 : ℝ) ^ ·); push_cast; omega
    dsimp [zTilde]
    by_cases h₁ : idx.val < l₁
    · rw [dite_eq_left h₁]
      let k : Fin l₁ := ⟨idx.val, h₁⟩
      have hidx : idx = inl₁ k := Fin.ext rfl
      change ‖z idx - qB₁ * z (inl₁ k) * qB₁‖ ≤ _
      rw [hidx]
      have hl : ‖z p₁ * z (inl₁ k) - z (inl₁ k)‖ ≤ δ := by
        have h := hrel_mem
          (RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.var p₁) (RatStarPoly.var (inl₁ k)))
            (RatStarPoly.var (inl₁ k)))
          (by
            unfold directSumRelsList; dsimp only [p₁, inl₁]
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩))))
            exact List.mem_cons_self)
        rwa [RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_var,
          RatStarPoly.eval_var] at h
      have hr : ‖z (inl₁ k) * z p₁ - z (inl₁ k)‖ ≤ δ := by
        have h := hrel_mem
          (RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.var (inl₁ k)) (RatStarPoly.var p₁))
            (RatStarPoly.var (inl₁ k)))
          (by
            unfold directSumRelsList; dsimp only [p₁, inl₁]
            refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩))))
            exact List.mem_cons_of_mem _ List.mem_cons_self)
        rwa [RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_var,
          RatStarPoly.eval_var] at h
      have hsplit : z (inl₁ k) - qB₁ * z (inl₁ k) * qB₁ =
          (z (inl₁ k) - z p₁ * z (inl₁ k)) +
            z p₁ * (z (inl₁ k) - z (inl₁ k) * z p₁) +
            (z p₁ - qB₁) * z (inl₁ k) * z p₁ +
            qB₁ * z (inl₁ k) * (z p₁ - qB₁) := by noncomm_ring
      rw [hsplit]
      have hqB₁_le : ‖qB₁‖ ≤ 1 := norm_isStarProjection_le_one_local hqB₁
      have ht1 : ‖z (inl₁ k) - z p₁ * z (inl₁ k)‖ ≤ η := by
        rw [norm_sub_rev]; exact hl.trans hδ_le_η
      have ht2 : ‖z p₁ * (z (inl₁ k) - z (inl₁ k) * z p₁)‖ ≤ 2 * η :=
        (norm_mul_le _ _).trans (by
          rw [norm_sub_rev]
          exact mul_le_mul hzp₁_le2 (hr.trans hδ_le_η) (norm_nonneg _) zero_le_two)
      have ht3 : ‖(z p₁ - qB₁) * z (inl₁ k) * z p₁‖ ≤ 2 * (MD + 1 : ℝ) * η := by
        calc
          ‖(z p₁ - qB₁) * z (inl₁ k) * z p₁‖
              ≤ ‖z p₁ - qB₁‖ * ‖z (inl₁ k)‖ * ‖z p₁‖ :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ η * (MD + 1 : ℝ) * 2 :=
            mul_le_mul
              (mul_le_mul hdist_q₁.le (hz_MD (inl₁ k)) (norm_nonneg _) hη0.le)
              hzp₁_le2 (norm_nonneg _) (by positivity)
          _ = 2 * (MD + 1 : ℝ) * η := by ring
      have ht4 : ‖qB₁ * z (inl₁ k) * (z p₁ - qB₁)‖ ≤ (MD + 1 : ℝ) * η := by
        calc
          ‖qB₁ * z (inl₁ k) * (z p₁ - qB₁)‖
              ≤ ‖qB₁‖ * ‖z (inl₁ k)‖ * ‖z p₁ - qB₁‖ :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * (MD + 1 : ℝ) * η :=
            mul_le_mul
              (mul_le_mul hqB₁_le (hz_MD (inl₁ k)) (norm_nonneg _) zero_le_one)
              hdist_q₁.le (norm_nonneg _) (by positivity)
          _ = (MD + 1 : ℝ) * η := by ring
      have htri := (norm_add_le _ (qB₁ * z (inl₁ k) * (z p₁ - qB₁))).trans
        (add_le_add ((norm_add_le _ ((z p₁ - qB₁) * z (inl₁ k) * z p₁)).trans
          (add_le_add (norm_add_le (z (inl₁ k) - z p₁ * z (inl₁ k))
            (z p₁ * (z (inl₁ k) - z (inl₁ k) * z p₁))) le_rfl)) le_rfl)
      have hMD_nn : (0 : ℝ) ≤ (MD : ℝ) := Nat.cast_nonneg MD
      exact (htri.trans (by nlinarith)).trans hcoeff_η
    · rw [dite_eq_right h₁]
      by_cases h₂ : idx.val < l₁ + l₂
      · rw [dite_eq_left h₂]
        let k : Fin l₂ := ⟨idx.val - l₁, by omega⟩
        have hidx : idx = inl₂ k := Fin.ext (by dsimp [inl₂, k]; omega)
        change ‖z idx - qB₂ * z (inl₂ k) * qB₂‖ ≤ _
        rw [hidx]
        have hzp₂_le2 : ‖z p₂‖ ≤ 2 := by
          have hb := hbounds p₂
          have hbd_eq : (D.bounds p₂).toReal = 1 := by
            dsimp [D, directSumFiniteCEPresentation, p₂]
            rw [dite_eq_right (by omega), dite_eq_right (by omega)]
            simp
          rw [hbd_eq] at hb
          linarith [hη1]
        have hl : ‖z p₂ * z (inl₂ k) - z (inl₂ k)‖ ≤ δ := by
          have h := hrel_mem
            (RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.var p₂) (RatStarPoly.var (inl₂ k)))
              (RatStarPoly.var (inl₂ k)))
            (by
              unfold directSumRelsList; dsimp only [p₂, inl₂]
              refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩)))
              exact List.mem_cons_self)
          rwa [RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_var,
            RatStarPoly.eval_var] at h
        have hr : ‖z (inl₂ k) * z p₂ - z (inl₂ k)‖ ≤ δ := by
          have h := hrel_mem
            (RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.var (inl₂ k)) (RatStarPoly.var p₂))
              (RatStarPoly.var (inl₂ k)))
            (by
              unfold directSumRelsList; dsimp only [p₂, inl₂]
              refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
                (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩)))
              exact List.mem_cons_of_mem _ List.mem_cons_self)
          rwa [RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_var,
            RatStarPoly.eval_var] at h
        have hsplit : z (inl₂ k) - qB₂ * z (inl₂ k) * qB₂ =
            (z (inl₂ k) - z p₂ * z (inl₂ k)) +
              z p₂ * (z (inl₂ k) - z (inl₂ k) * z p₂) +
              (z p₂ - qB₂) * z (inl₂ k) * z p₂ +
              qB₂ * z (inl₂ k) * (z p₂ - qB₂) := by noncomm_ring
        rw [hsplit]
        have hqB₂_le : ‖qB₂‖ ≤ 1 := norm_isStarProjection_le_one_local hqB₂
        have ht1 : ‖z (inl₂ k) - z p₂ * z (inl₂ k)‖ ≤ η := by
          rw [norm_sub_rev]; exact hl.trans hδ_le_η
        have ht2 : ‖z p₂ * (z (inl₂ k) - z (inl₂ k) * z p₂)‖ ≤ 2 * η :=
          (norm_mul_le _ _).trans (by
            rw [norm_sub_rev]
            exact mul_le_mul hzp₂_le2 (hr.trans hδ_le_η) (norm_nonneg _) zero_le_two)
        have ht3 : ‖(z p₂ - qB₂) * z (inl₂ k) * z p₂‖ ≤ 4 * (MD + 1 : ℝ) * η := by
          calc
            ‖(z p₂ - qB₂) * z (inl₂ k) * z p₂‖
                ≤ ‖z p₂ - qB₂‖ * ‖z (inl₂ k)‖ * ‖z p₂‖ :=
                  (norm_mul_le _ _).trans
                    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ (2 * η) * (MD + 1 : ℝ) * 2 :=
              mul_le_mul
                (mul_le_mul hdist_q₂ (hz_MD (inl₂ k)) (norm_nonneg _) (by positivity))
                hzp₂_le2 (norm_nonneg _) (by positivity)
            _ = 4 * (MD + 1 : ℝ) * η := by ring
        have ht4 : ‖qB₂ * z (inl₂ k) * (z p₂ - qB₂)‖ ≤ 2 * (MD + 1 : ℝ) * η := by
          calc
            ‖qB₂ * z (inl₂ k) * (z p₂ - qB₂)‖
                ≤ ‖qB₂‖ * ‖z (inl₂ k)‖ * ‖z p₂ - qB₂‖ :=
                  (norm_mul_le _ _).trans
                    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ 1 * (MD + 1 : ℝ) * (2 * η) :=
              mul_le_mul
                (mul_le_mul hqB₂_le (hz_MD (inl₂ k)) (norm_nonneg _) zero_le_one)
                hdist_q₂ (norm_nonneg _) (by positivity)
            _ = 2 * (MD + 1 : ℝ) * η := by ring
        have htri := (norm_add_le _ (qB₂ * z (inl₂ k) * (z p₂ - qB₂))).trans
          (add_le_add ((norm_add_le _ ((z p₂ - qB₂) * z (inl₂ k) * z p₂)).trans
            (add_le_add (norm_add_le (z (inl₂ k) - z p₂ * z (inl₂ k))
              (z p₂ * (z (inl₂ k) - z (inl₂ k) * z p₂))) le_rfl)) le_rfl)
        have hMD_nn : (0 : ℝ) ≤ (MD : ℝ) := Nat.cast_nonneg MD
        exact (htri.trans (by nlinarith)).trans hcoeff_η
      · rw [dite_eq_right h₂]
        by_cases h₃ : idx.val = l₁ + l₂
        · rw [ite_eq_left h₃]
          have hidx : idx = p₁ := Fin.ext h₃
          rw [hidx]
          have hMD_nn : (0 : ℝ) ≤ (MD : ℝ) := Nat.cast_nonneg MD
          exact hdist_q₁.le.trans ((by nlinarith : η ≤ (6 * (MD + 1 : ℝ) + 6) * η).trans hcoeff_η)
        · rw [ite_eq_right h₃]
          have hidx : idx = p₂ := Fin.ext (by have := idx.isLt; dsimp [p₂]; omega)
          rw [hidx]
          have hMD_nn : (0 : ℝ) ≤ (MD : ℝ) := Nat.cast_nonneg MD
          exact hdist_q₂.trans ((by nlinarith : 2 * η ≤ (6 * (MD + 1 : ℝ) + 6) * η).trans hcoeff_η)
  -- Verify `w₁` is a `2 ^ (-mod₁ (n + 2))`-representation of `P₁` in `Corner qB₁ hqB₁`:
  have hw₁_bounds : ∀ k : Fin l₁,
      ‖w₁ k‖ ≤ (P₁.bounds k).toReal + (2 : ℝ) ^ (-(mod₁ (n + 2) : ℤ)) := by
    intro k
    change ‖qB₁ * z (inl₁ k) * qB₁‖ ≤ _
    have hb := hbounds (inl₁ k)
    have hbd_eq : (D.bounds (inl₁ k)).toReal = (P₁.bounds k).toReal := by
      dsimp [D, directSumFiniteCEPresentation, inl₁]; rw [dite_eq_left k.isLt]
    rw [hbd_eq] at hb
    have hδ_le : δ ≤ (2 : ℝ) ^ (-(mod₁ (n + 2) : ℤ)) := by
      refine twoPow_neg_sub_le (mod₁ (n + 2)) (modD n) ?_
      have h1 : mod₁ (n + 2) + 1 ≤ dLip n := by
        have hbase_le : mod₁ (n + 2) + 1 ≤
            max (n + 2) (max (mod₁ (n + 2) + 1) (mod₂ (n + 2) + 1)) :=
          (le_max_left _ _).trans (le_max_right _ _)
        have hfold_ge : ∀ (L : List (RatStarPoly ℕ)) (t b : ℕ),
            b ≤ L.foldr (fun p acc ↦ max (lipExponent MD p t) acc) b := by
          intro L t b
          induction L with | nil => rfl | cons _ _ ih => exact ih.trans (le_max_right _ _)
        exact hbase_le.trans ((hfold_ge _ _ _).trans (hfold_ge _ _ _))
      dsimp [modD, eProj]; omega
    calc
      ‖qB₁ * z (inl₁ k) * qB₁‖ ≤ ‖qB₁‖ * ‖z (inl₁ k)‖ * ‖qB₁‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ((P₁.bounds k).toReal + δ) * 1 :=
        mul_le_mul
          (mul_le_mul (norm_isStarProjection_le_one_local hqB₁) hb (norm_nonneg _) zero_le_one)
          (norm_isStarProjection_le_one_local hqB₁) (norm_nonneg _)
            (mul_nonneg zero_le_one (add_nonneg (P₁.bounds k).toReal_nonneg hδ0.le))
      _ ≤ (P₁.bounds k).toReal + (2 : ℝ) ^ (-(mod₁ (n + 2) : ℤ)) := by linarith
  have hw₁_rels : ∀ i : Fin m₁, ‖(P₁.rels i).eval w₁‖ ≤ (2 : ℝ) ^ (-(mod₁ (n + 2) : ℤ)) := by
    intro i
    let relP := RatStarPoly.relativizeToCorner (RatStarPoly.var p₁) ((P₁.rels i).mapVars inl₁)
    -- `((P₁.rels i).eval w₁).val = relP.eval zTilde`:
    let c₁All : Fin (l₁ + l₂ + 2) → Corner qB₁ hqB₁ := fun u ↦ Corner.compress qB₁ hqB₁ (zTilde u)
    have hw₁_c : c₁All ∘ inl₁ = w₁ := by
      funext k; apply Corner.ext
      dsimp [c₁All]
      rw [Corner.val_compress]
      dsimp [zTilde, inl₁]
      rw [dite_eq_left k.isLt]
      exact (w₁ k).prop
    have heval_c : relP.eval zTilde = ((P₁.rels i).eval w₁).val := by
      have h1 : relP.eval zTilde = relP.eval (fun u ↦ (c₁All u).val) := by
        have hrel_map : relP =
            (RatStarPoly.relativizeToCorner (RatStarPoly.var (Sum.inr ()))
              ((P₁.rels i).mapVars Sum.inl)).mapVars (Sum.elim inl₁ fun _ ↦ p₁) :=
          RatStarPoly.relativizeToCorner_var_mapVars_sum inl₁ p₁ (P₁.rels i)
        rw [hrel_map, RatStarPoly.eval_mapVars, RatStarPoly.eval_mapVars]
        congr 1; funext s; cases s with
        | inl k =>
          dsimp [c₁All]
          rw [Corner.val_compress]
          dsimp [zTilde, inl₁]
          rw [dite_eq_left k.isLt]
          exact ((w₁ k).prop).symm
        | inr _ =>
          dsimp [c₁All]
          rw [Corner.val_compress]
          dsimp [zTilde, p₁]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left rfl,
            hqB₁.isIdempotentElem.eq, hqB₁.isIdempotentElem.eq]
      rw [h1,
        RatStarPoly.eval_relativizeToCorner_eq_corner_val qB₁ hqB₁ c₁All (RatStarPoly.var p₁)
          (by
            rw [RatStarPoly.eval_var]
            dsimp [c₁All]
            rw [Corner.val_compress]
            dsimp [zTilde, p₁]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left rfl,
              hqB₁.isIdempotentElem.eq, hqB₁.isIdempotentElem.eq]),
        RatStarPoly.eval_mapVars, hw₁_c]
    change ‖((P₁.rels i).eval w₁).val‖ ≤ _
    rw [← heval_c]
    have hz_rel : ‖relP.eval z‖ ≤ δ :=
      hrel_mem relP (by
        unfold directSumRelsList; dsimp only [relP, p₁, inl₁]
        exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_finRange i))))
    -- Bound `‖relP.eval zTilde - relP.eval z‖ < 2 ^ (-(mod₁ (n + 2) + 1))` via `lipExponent`:
    have hlip_le : lipExponent MD (relP.mapVars Fin.val) (mod₁ (n + 2) + 1) ≤ dLip n := by
      have hmem : relP.mapVars Fin.val ∈ rel₁Nat :=
        List.mem_map_of_mem (List.mem_finRange i)
      have hfold_ge : ∀ (L : List (RatStarPoly ℕ)) (t b : ℕ),
          b ≤ L.foldr (fun p acc ↦ max (lipExponent MD p t) acc) b := by
        intro L t b
        induction L with | nil => rfl | cons _ _ ih => exact ih.trans (le_max_right _ _)
      have h1 : lipExponent MD (relP.mapVars Fin.val) (mod₁ (n + 2) + 1) ≤
          rel₁Nat.foldr (fun p acc ↦ max (lipExponent MD p (mod₁ (n + 2) + 1)) acc)
            (max (n + 2) (max (mod₁ (n + 2) + 1) (mod₂ (n + 2) + 1))) := by
        generalize (max (n + 2) (max (mod₁ (n + 2) + 1) (mod₂ (n + 2) + 1))) = base
        revert hmem
        generalize rel₁Nat = L
        intro hmem
        induction L with
        | nil => simp at hmem
        | cons hd tl ih =>
          rcases List.mem_cons.mp hmem with rfl | htl
          · exact le_max_left _ _
          · exact (ih htl).trans (le_max_right _ _)
      exact h1.trans (hfold_ge _ _ _)
    have hdiff_lt : ‖relP.eval zTilde - relP.eval z‖ <
        (2 : ℝ) ^ (-((mod₁ (n + 2) + 1 : ℕ) : ℤ)) := by
      have heval_ext : ∀ w : Fin (l₁ + l₂ + 2) → B,
          (relP.mapVars Fin.val).eval (extendFin w) = relP.eval w := fun w ↦ by
        rw [RatStarPoly.eval_mapVars]; congr 1; funext u; simp
      rw [← heval_ext zTilde, ← heval_ext z]
      apply norm_eval_sub_lt_of_lipExponent MD (relP.mapVars Fin.val) (mod₁ (n + 2) + 1)
      · intro v; by_cases hv : v < l₁ + l₂ + 2
        · simpa [hv] using hzTilde_MD ⟨v, hv⟩
        · rw [extendFin_not_lt _ hv, norm_zero]; positivity
      · intro v; by_cases hv : v < l₁ + l₂ + 2
        · simpa [hv] using hz_MD ⟨v, hv⟩
        · rw [extendFin_not_lt _ hv, norm_zero]; positivity
      · intro v; by_cases hv : v < l₁ + l₂ + 2
        · rw [extendFin_lt _ hv, extendFin_lt _ hv, norm_sub_rev]
          exact (hz_zTilde_diff ⟨v, hv⟩).trans (twoPow_neg_sub_le _ _ hlip_le)
        · simp [hv]
    have hδ_le_half : δ ≤ (2 : ℝ) ^ (-((mod₁ (n + 2) + 1 : ℕ) : ℤ)) := by
      refine twoPow_neg_sub_le (mod₁ (n + 2) + 1) (modD n) ?_
      have h1 : mod₁ (n + 2) + 1 ≤ dLip n := by
        have hfold_ge : ∀ (L : List (RatStarPoly ℕ)) (t b : ℕ),
            b ≤ L.foldr (fun p acc ↦ max (lipExponent MD p t) acc) b := by
          intro L t b
          induction L with | nil => rfl | cons _ _ ih => exact ih.trans (le_max_right _ _)
        exact ((le_max_left _ _).trans (le_max_right _ _)).trans
          ((hfold_ge _ _ _).trans (hfold_ge _ _ _))
      dsimp [modD, eProj]; omega
    have htwo_sum : 2 * (2 : ℝ) ^ (-((mod₁ (n + 2) + 1 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(mod₁ (n + 2) : ℤ)) := by
      have hlhs : 2 * (2 : ℝ) ^ (-((mod₁ (n + 2) + 1 : ℕ) : ℤ)) =
          (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-((mod₁ (n + 2) + 1 : ℕ) : ℤ)) := by norm_num
      rw [hlhs, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      apply congrArg ((2 : ℝ) ^ ·); push_cast; omega
    have htri : ‖relP.eval zTilde‖ ≤ ‖relP.eval z‖ + ‖relP.eval zTilde - relP.eval z‖ := by
      have : relP.eval zTilde = relP.eval z + (relP.eval zTilde - relP.eval z) := by abel
      exact (congrArg norm this).le.trans (norm_add_le _ _)
    linarith
  -- Symmetric verification for `w₂` in `Corner qB₂ hqB₂`:
  have hw₂_bounds : ∀ k : Fin l₂,
      ‖w₂ k‖ ≤ (P₂.bounds k).toReal + (2 : ℝ) ^ (-(mod₂ (n + 2) : ℤ)) := by
    intro k
    change ‖qB₂ * z (inl₂ k) * qB₂‖ ≤ _
    have hb := hbounds (inl₂ k)
    have hbd_eq : (D.bounds (inl₂ k)).toReal = (P₂.bounds k).toReal := by
      dsimp [D, directSumFiniteCEPresentation, inl₂]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      congr 2; ext; simp
    rw [hbd_eq] at hb
    have hδ_le : δ ≤ (2 : ℝ) ^ (-(mod₂ (n + 2) : ℤ)) := by
      refine twoPow_neg_sub_le (mod₂ (n + 2)) (modD n) ?_
      have hfold_ge : ∀ (L : List (RatStarPoly ℕ)) (t b : ℕ),
          b ≤ L.foldr (fun p acc ↦ max (lipExponent MD p t) acc) b := by
        intro L t b
        induction L with | nil => rfl | cons _ _ ih => exact ih.trans (le_max_right _ _)
      have h1 : mod₂ (n + 2) + 1 ≤ dLip n :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans
          ((hfold_ge _ _ _).trans (hfold_ge _ _ _))
      dsimp [modD, eProj]; omega
    calc
      ‖qB₂ * z (inl₂ k) * qB₂‖ ≤ ‖qB₂‖ * ‖z (inl₂ k)‖ * ‖qB₂‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ((P₂.bounds k).toReal + δ) * 1 :=
        mul_le_mul
          (mul_le_mul (norm_isStarProjection_le_one_local hqB₂) hb (norm_nonneg _) zero_le_one)
          (norm_isStarProjection_le_one_local hqB₂) (norm_nonneg _)
            (mul_nonneg zero_le_one (add_nonneg (P₂.bounds k).toReal_nonneg hδ0.le))
      _ ≤ (P₂.bounds k).toReal + (2 : ℝ) ^ (-(mod₂ (n + 2) : ℤ)) := by linarith
  have hw₂_rels : ∀ i : Fin m₂, ‖(P₂.rels i).eval w₂‖ ≤ (2 : ℝ) ^ (-(mod₂ (n + 2) : ℤ)) := by
    intro i
    let relP := RatStarPoly.relativizeToCorner (RatStarPoly.var p₂) ((P₂.rels i).mapVars inl₂)
    let c₂All : Fin (l₁ + l₂ + 2) → Corner qB₂ hqB₂ := fun u ↦ Corner.compress qB₂ hqB₂ (zTilde u)
    have hw₂_c : c₂All ∘ inl₂ = w₂ := by
      funext k; apply Corner.ext
      dsimp [c₂All]
      rw [Corner.val_compress]
      dsimp [zTilde, inl₂]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      have hsub : (⟨l₁ + k.val - l₁, by omega⟩ : Fin l₂) = k := by ext; simp
      rw [hsub]
      exact (w₂ k).prop
    have heval_c : relP.eval zTilde = ((P₂.rels i).eval w₂).val := by
      have h1 : relP.eval zTilde = relP.eval (fun u ↦ (c₂All u).val) := by
        have hrel_map : relP =
            (RatStarPoly.relativizeToCorner (RatStarPoly.var (Sum.inr ()))
              ((P₂.rels i).mapVars Sum.inl)).mapVars (Sum.elim inl₂ fun _ ↦ p₂) :=
          RatStarPoly.relativizeToCorner_var_mapVars_sum inl₂ p₂ (P₂.rels i)
        rw [hrel_map, RatStarPoly.eval_mapVars, RatStarPoly.eval_mapVars]
        congr 1; funext s; cases s with
        | inl k =>
          dsimp [c₂All]
          rw [Corner.val_compress]
          dsimp [zTilde, inl₂]
          rw [dite_eq_right (by omega), dite_eq_left (by omega)]
          have hsub : (⟨l₁ + k.val - l₁, by omega⟩ : Fin l₂) = k := by ext; simp
          rw [hsub, (w₂ k).prop]
        | inr _ =>
          dsimp [c₂All]
          rw [Corner.val_compress]
          dsimp [zTilde, p₂]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
            hqB₂.isIdempotentElem.eq, hqB₂.isIdempotentElem.eq]
      rw [h1,
        RatStarPoly.eval_relativizeToCorner_eq_corner_val qB₂ hqB₂ c₂All (RatStarPoly.var p₂)
          (by
            rw [RatStarPoly.eval_var]
            dsimp [c₂All]
            rw [Corner.val_compress]
            dsimp [zTilde, p₂]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega),
              hqB₂.isIdempotentElem.eq, hqB₂.isIdempotentElem.eq]),
        RatStarPoly.eval_mapVars, hw₂_c]
    change ‖((P₂.rels i).eval w₂).val‖ ≤ _
    rw [← heval_c]
    have hz_rel : ‖relP.eval z‖ ≤ δ :=
      hrel_mem relP (by
        unfold directSumRelsList; dsimp only [relP, p₂, inl₂]
        exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)))
    have hlip_le : lipExponent MD (relP.mapVars Fin.val) (mod₂ (n + 2) + 1) ≤ dLip n := by
      have hmem : relP.mapVars Fin.val ∈ rel₂Nat :=
        List.mem_map_of_mem (List.mem_finRange i)
      dsimp [dLip]
      generalize (rel₁Nat.foldr (fun p acc ↦ max (lipExponent MD p (mod₁ (n + 2) + 1)) acc)
        (max (n + 2) (max (mod₁ (n + 2) + 1) (mod₂ (n + 2) + 1)))) = b₁
      revert hmem
      generalize rel₂Nat = L
      intro hmem
      induction L with
      | nil => simp at hmem
      | cons hd tl ih =>
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact le_max_left _ _
        · exact (ih htl).trans (le_max_right _ _)
    have hdiff_lt : ‖relP.eval zTilde - relP.eval z‖ <
        (2 : ℝ) ^ (-((mod₂ (n + 2) + 1 : ℕ) : ℤ)) := by
      have heval_ext : ∀ w : Fin (l₁ + l₂ + 2) → B,
          (relP.mapVars Fin.val).eval (extendFin w) = relP.eval w := fun w ↦ by
        rw [RatStarPoly.eval_mapVars]; congr 1; funext u; simp
      rw [← heval_ext zTilde, ← heval_ext z]
      apply norm_eval_sub_lt_of_lipExponent MD (relP.mapVars Fin.val) (mod₂ (n + 2) + 1)
      · intro v; by_cases hv : v < l₁ + l₂ + 2
        · simpa [hv] using hzTilde_MD ⟨v, hv⟩
        · rw [extendFin_not_lt _ hv, norm_zero]; positivity
      · intro v; by_cases hv : v < l₁ + l₂ + 2
        · simpa [hv] using hz_MD ⟨v, hv⟩
        · rw [extendFin_not_lt _ hv, norm_zero]; positivity
      · intro v; by_cases hv : v < l₁ + l₂ + 2
        · rw [extendFin_lt _ hv, extendFin_lt _ hv, norm_sub_rev]
          exact (hz_zTilde_diff ⟨v, hv⟩).trans (twoPow_neg_sub_le _ _ hlip_le)
        · simp [hv]
    have hδ_le_half : δ ≤ (2 : ℝ) ^ (-((mod₂ (n + 2) + 1 : ℕ) : ℤ)) := by
      refine twoPow_neg_sub_le (mod₂ (n + 2) + 1) (modD n) ?_
      have hfold_ge : ∀ (L : List (RatStarPoly ℕ)) (t b : ℕ),
          b ≤ L.foldr (fun p acc ↦ max (lipExponent MD p t) acc) b := by
        intro L t b
        induction L with | nil => rfl | cons _ _ ih => exact ih.trans (le_max_right _ _)
      have h1 : mod₂ (n + 2) + 1 ≤ dLip n :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans
          ((hfold_ge _ _ _).trans (hfold_ge _ _ _))
      dsimp [modD, eProj]; omega
    have htwo_sum : 2 * (2 : ℝ) ^ (-((mod₂ (n + 2) + 1 : ℕ) : ℤ)) =
        (2 : ℝ) ^ (-(mod₂ (n + 2) : ℤ)) := by
      have hlhs : 2 * (2 : ℝ) ^ (-((mod₂ (n + 2) + 1 : ℕ) : ℤ)) =
          (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-((mod₂ (n + 2) + 1 : ℕ) : ℤ)) := by norm_num
      rw [hlhs, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      apply congrArg ((2 : ℝ) ^ ·); push_cast; omega
    have htri : ‖relP.eval zTilde‖ ≤ ‖relP.eval z‖ + ‖relP.eval zTilde - relP.eval z‖ := by
      have : relP.eval zTilde = relP.eval z + (relP.eval zTilde - relP.eval z) := by abel
      exact (congrArg norm this).le.trans (norm_add_le _ _)
    linarith
  -- Apply `P₁` and `P₂` weak stability in the two orthogonal corners of `B`:
  obtain ⟨φ₁, hφ₁⟩ := hspec₁ (n + 2) w₁ hw₁_rels hw₁_bounds
  obtain ⟨φ₂, hφ₂⟩ := hspec₂ (n + 2) w₂ hw₂_rels hw₂_bounds
  have hqB₁₂_orth : qB₁ * qB₂ = 0 ∧ qB₂ * qB₁ = 0 :=
    ⟨by dsimp [qB₂]; rw [mul_sub, mul_one, hqB₁.isIdempotentElem.eq, sub_self],
     by dsimp [qB₂]; rw [sub_mul, one_mul, hqB₁.isIdempotentElem.eq, sub_self]⟩
  let sumHom : P₁.Algebra × P₂.Algebra →⋆ₐ[ℂ] B :=
    { toFun := fun ab ↦ (φ₁ ab.1).val + (φ₂ ab.2).val
      map_one' := by
        simp only [Prod.fst_one, Prod.snd_one, map_one, Corner.val_one]; dsimp [qB₂]; abel
      map_mul' := fun ab cd ↦ by
        have hc1 : (φ₁ ab.1).val * (φ₂ cd.2).val = 0 := by
          rw [← Corner.mul_right (φ₁ ab.1), ← Corner.mul_left (φ₂ cd.2), mul_assoc,
            ← mul_assoc qB₁ qB₂, hqB₁₂_orth.1, zero_mul, mul_zero]
        have hc2 : (φ₂ ab.2).val * (φ₁ cd.1).val = 0 := by
          rw [← Corner.mul_right (φ₂ ab.2), ← Corner.mul_left (φ₁ cd.1), mul_assoc,
            ← mul_assoc qB₂ qB₁, hqB₁₂_orth.2, zero_mul, mul_zero]
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Corner.val_mul]
        rw [add_mul, mul_add, mul_add, hc1, hc2, add_zero, zero_add]
      map_zero' := by simp
      map_add' := fun ab cd ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, Corner.val_add]
        abel
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Prod.smul_fst, Prod.fst_one, Prod.smul_snd,
          Prod.snd_one, map_smul, map_one, Corner.val_smul, Corner.val_one, ← smul_add]
        dsimp [qB₂]; simp
      map_star' := fun ab ↦ by
        simp only [Prod.star_def, map_star, Corner.val_star, star_add] }
  let φ : D.Algebra →⋆ₐ[ℂ] B := sumHom.comp (equivDirectSum P₁ P₂).toStarAlgHom
  refine ⟨φ, fun idx ↦ ?_⟩
  have hdLip_ge_n2 : n + 2 ≤ dLip n := by
    have hfold_ge : ∀ (L : List (RatStarPoly ℕ)) (t b : ℕ),
        b ≤ L.foldr (fun p acc ↦ max (lipExponent MD p t) acc) b := by
      intro L t b; induction L with | nil => rfl | cons _ _ ih => exact ih.trans (le_max_right _ _)
    exact (le_max_left _ _).trans ((hfold_ge _ _ _).trans (hfold_ge _ _ _))
  have hz_zTilde_n2 : ‖zTilde idx - z idx‖ ≤ (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
    rw [norm_sub_rev]
    exact (hz_zTilde_diff idx).trans (twoPow_neg_sub_le _ _ hdLip_ge_n2)
  have hφ_zTilde_n2 : ‖φ (D.gen idx) - zTilde idx‖ ≤ (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
    change ‖sumHom (equivDirectSum P₁ P₂ (D.gen idx)) - zTilde idx‖ ≤ _
    have heq_e : equivDirectSum P₁ P₂ (D.gen idx) =
        if h₁ : idx.val < l₁ then (P₁.gen ⟨idx.val, h₁⟩, 0)
        else if h₂ : idx.val < l₁ + l₂ then (0, P₂.gen ⟨idx.val - l₁, by omega⟩)
        else if idx.val = l₁ + l₂ then (1, 0)
        else (0, 1) := by
      unfold equivDirectSum
      exact D.lift_gen _ _ _ idx
    rw [heq_e]
    dsimp [zTilde]
    by_cases h₁ : idx.val < l₁
    · rw [dite_eq_left h₁, dite_eq_left h₁]
      dsimp [sumHom]; rw [map_zero, Corner.val_zero, add_zero]
      exact (hφ₁ ⟨idx.val, h₁⟩).le
    · rw [dite_eq_right h₁, dite_eq_right h₁]
      by_cases h₂ : idx.val < l₁ + l₂
      · rw [dite_eq_left h₂, dite_eq_left h₂]
        dsimp [sumHom]; rw [map_zero, Corner.val_zero, zero_add]
        exact (hφ₂ ⟨idx.val - l₁, by omega⟩).le
      · rw [dite_eq_right h₂, dite_eq_right h₂]
        by_cases h₃ : idx.val = l₁ + l₂
        · rw [ite_eq_left h₃, ite_eq_left h₃]; dsimp [sumHom]
          rw [map_one, map_zero, Corner.val_one, Corner.val_zero, add_zero, sub_self, norm_zero]
          positivity
        · rw [ite_eq_right h₃, ite_eq_right h₃]; dsimp [sumHom]
          rw [map_zero, map_one, Corner.val_zero, Corner.val_one, zero_add, sub_self, norm_zero]
          positivity
  have hsplit : φ (D.gen idx) - z idx =
      (φ (D.gen idx) - zTilde idx) + (zTilde idx - z idx) := by abel
  rw [hsplit]
  have hlt : 2 * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(n : ℤ)) := by
    have h4 : (2 : ℝ) ^ (-(n : ℤ)) = 4 * (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) := by
      have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) := by norm_num
      rw [h4_eq, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      apply congrArg ((2 : ℝ) ^ ·); push_cast; omega
    rw [h4]
    linarith [show (0 : ℝ) < (2 : ℝ) ^ (-((n + 2 : ℕ) : ℤ)) by positivity]
  exact ((norm_add_le _ _).trans (add_le_add hφ_zTilde_n2 hz_zTilde_n2)).trans_lt
    (by linarith)

end DirectSumCorollary6

end Papers.arxiv_2303_02301
