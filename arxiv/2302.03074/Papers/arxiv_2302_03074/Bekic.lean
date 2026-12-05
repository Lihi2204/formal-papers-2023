module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Bhaskar, Jane Chandlee, Adam
   Jardine, "Rational functions via recursive schemes", arXiv:2302.03074,
   https://arxiv.org/abs/2302.03074. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03074.NormalForm
public import Mathlib.Order.FixedPoints
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Hom.Basic

/-!
# Bekić's Lemma and Crossing-Profile Semantics for Normal-Form BMRS

This module provides an elementary denotational bridge between normal-form BMRS evaluation and
finite-state crossing profiles:

1. `bekic_lfp`: Bekić's Lemma for simultaneous least fixed points on products of complete
   lattices (`Mathlib.Order.FixedPoints`).
2. `globalLfp` and `eval_call_iff_globalLfp`: least-fixed-point characterization of `Eval` for
   normal-form headless BMRS on any string `s`.
3. `profile`, `profileInit`, `profileStep`, `endValSingleton`, `endValStep`: prefix crossing
   profiles mapping a right-boundary oracle valuation to the valuation at the rightmost index of
   a nonempty prefix, together with their inductive recurrences (`profile_singleton`,
   `profile_append_singleton`, `globalLfp_singleton`, `globalLfp_append_singleton_last`,
   `globalLfp_append_singleton_left`, `globalLfp_eq_profile_next`).
4. `profile_const_of_isPredBMRS`: for predecessor schemes (`BMRS^P`), crossing profiles are
   constant functions independent of the right boundary oracle.
-/

public section

namespace Papers.arxiv_2302_03074

/-! ## Bekić's Lemma on complete lattices -/

/-- Conjugation of `OrderHom.lfp` along an order isomorphism between complete lattices. -/
theorem lfp_conj_orderIso {A B : Type*} [CompleteLattice A] [CompleteLattice B]
    (e : A ≃o B) (G : A →o A) :
    e G.lfp =
      (e.toOrderEmbedding.toOrderHom.comp (G.comp e.symm.toOrderEmbedding.toOrderHom)).lfp := by
  let H : B →o B := e.toOrderEmbedding.toOrderHom.comp (G.comp e.symm.toOrderEmbedding.toOrderHom)
  apply le_antisymm
  · have hle : G.lfp ≤ e.symm H.lfp := by
      apply OrderHom.lfp_le
      have hfix : H H.lfp = H.lfp := OrderHom.map_lfp H
      have hH : e (G (e.symm H.lfp)) = H H.lfp := rfl
      have heq : G (e.symm H.lfp) = e.symm H.lfp := by
        calc
          G (e.symm H.lfp) = e.symm (e (G (e.symm H.lfp))) := (e.symm_apply_apply _).symm
          _ = e.symm (H H.lfp) := congrArg e.symm hH
          _ = e.symm H.lfp := congrArg e.symm hfix
      exact heq.le
    exact (e.le_symm_apply).mp hle
  · apply OrderHom.lfp_le
    change e (G (e.symm (e G.lfp))) ≤ e G.lfp
    rw [e.symm_apply_apply, OrderHom.map_lfp]

/-- Bekić's Lemma: the simultaneous least fixed point of `(F₁, F₂)` on `L₁ × L₂` equals
`(x*(y₀), y₀)` where `x*(y) = lfp (fun x ↦ F₁ (x, y))` and `y₀ = lfp (fun y ↦ F₂ (x*(y), y))`. -/
theorem bekic_lfp {L₁ L₂ : Type*} [CompleteLattice L₁] [CompleteLattice L₂]
    (F₁ : L₁ × L₂ →o L₁) (F₂ : L₁ × L₂ →o L₂) :
    let F : L₁ × L₂ →o L₁ × L₂ :=
      ⟨fun p ↦ (F₁ p, F₂ p), fun _ _ h ↦ ⟨F₁.monotone h, F₂.monotone h⟩⟩
    let xstar : L₂ →o L₁ :=
      ⟨fun y ↦ (⟨fun x ↦ F₁ (x, y), fun _ _ h ↦ F₁.monotone ⟨h, le_rfl⟩⟩ : L₁ →o L₁).lfp,
        fun y₁ y₂ h ↦ by
          let f₁ : L₁ →o L₁ := ⟨fun x ↦ F₁ (x, y₁), fun _ _ hx ↦ F₁.monotone ⟨hx, le_rfl⟩⟩
          let f₂ : L₁ →o L₁ := ⟨fun x ↦ F₁ (x, y₂), fun _ _ hx ↦ F₁.monotone ⟨hx, le_rfl⟩⟩
          exact OrderHom.lfp_le f₁ (le_trans (F₁.monotone (a := (f₂.lfp, y₁)) (b := (f₂.lfp, y₂))
            ⟨le_rfl, h⟩) (OrderHom.map_lfp f₂).le)⟩
    let g₂ : L₂ →o L₂ :=
      ⟨fun y ↦ F₂ (xstar y, y), fun _ _ h ↦ F₂.monotone ⟨xstar.monotone h, h⟩⟩
    F.lfp = (xstar g₂.lfp, g₂.lfp) := by
  intro F xstar g₂
  apply le_antisymm
  · apply OrderHom.lfp_le
    refine ⟨?_, ?_⟩
    · exact (OrderHom.map_lfp
        (⟨fun x ↦ F₁ (x, g₂.lfp), fun _ _ h ↦ F₁.monotone ⟨h, le_rfl⟩⟩ : L₁ →o L₁)).le
    · exact (OrderHom.map_lfp g₂).le
  · have hfix : F F.lfp = F.lfp := OrderHom.map_lfp F
    have h1 : F₁ (F.lfp.1, F.lfp.2) = F.lfp.1 := congrArg Prod.fst hfix
    have h2 : F₂ (F.lfp.1, F.lfp.2) = F.lfp.2 := congrArg Prod.snd hfix
    have hx : xstar F.lfp.2 ≤ F.lfp.1 :=
      OrderHom.lfp_le (⟨fun x ↦ F₁ (x, F.lfp.2), fun _ _ h ↦ F₁.monotone ⟨h, le_rfl⟩⟩ : L₁ →o L₁)
        h1.le
    have hy : g₂.lfp ≤ F.lfp.2 :=
      OrderHom.lfp_le g₂ (le_trans (F₂.monotone ⟨hx, le_rfl⟩) h2.le)
    exact ⟨le_trans (xstar.monotone hy) hx, hy⟩

/-- Order isomorphism splitting `Fin (n + 1) → L` into `(Fin n → L) × L` at the last coordinate. -/
private def finSnocOrderIso (n : ℕ) (L : Type*) [Preorder L] :
    (Fin (n + 1) → L) ≃o (Fin n → L) × L where
  toFun V := (fun i ↦ V i.castSucc, V (Fin.last n))
  invFun p i := if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2
  left_inv V := by
    funext i
    by_cases h : i.val < n
    · simp only [h, ↓reduceDIte]
      congr 1
    · simp only [h, ↓reduceDIte]
      have hi : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      rw [hi]
  right_inv p := by
    ext i
    · simp [Fin.castSucc]
    · simp [Fin.last]
  map_rel_iff' := by
    intro V W
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases h : i.val < n
      · exact h1 ⟨i.val, h⟩
      · have hi : i = Fin.last n := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
        rw [hi]
        exact h2
    · intro h
      exact ⟨fun i ↦ h i.castSucc, h (Fin.last n)⟩

/-! ## Normal-form local valuation lattice -/

/-- A local partial boolean valuation of recursive functions `F` at a single string index. -/
abbrev LocalVal (F : Type*) := F → Bool → Prop

theorem finite_localVal (F : Type*) [Finite F] : Finite (LocalVal F) := by
  classical
  let _ : Fintype Prop := Fintype.ofEquiv Bool Equiv.propEquivBool.symm
  let _ : Fintype F := Fintype.ofFinite F
  exact Fintype.finite (inferInstance : Fintype (LocalVal F))

theorem finite_localVal_orderHom (F : Type*) [Finite F] :
    Finite (LocalVal F →o LocalVal F) := by
  classical
  let _ : Fintype Prop := Fintype.ofEquiv Bool Equiv.propEquivBool.symm
  let _ : Fintype F := Fintype.ofFinite F
  have _ : Finite (LocalVal F → LocalVal F) :=
    Fintype.finite (inferInstance : Fintype (LocalVal F → LocalVal F))
  exact Finite.of_injective (fun P : LocalVal F →o LocalVal F ↦ (P : LocalVal F → LocalVal F))
    DFunLike.coe_injective

/-- One-step relational evaluation of a normal-form boolean term at a position with character `a`,
boundary flags `isMin`/`isMax`, left neighbor valuation `vL`, current valuation `vC`, and right
neighbor valuation `vR`. -/
def evalNF {β F : Type*} (a : β) (isMin isMax : Bool) (vL vC vR : LocalVal F) :
    Term β F .bool → Bool → Prop
  | .tt, b => b = true
  | .ff, b => b = false
  | .char σ .var, b => (a = σ ∧ b = true) ∨ (a ≠ σ ∧ b = false)
  | .isMin .var, b => b = isMin
  | .isMax .var, b => b = isMax
  | .call f .var, b => vC f b
  | .call f (.pred .var), b => (if isMin then vC else vL) f b
  | .call f (.succ .var), b => (if isMax then vC else vR) f b
  | .ite c t₁ t₂, b =>
      (evalNF a isMin isMax vL vC vR c true ∧ evalNF a isMin isMax vL vC vR t₁ b) ∨
      (evalNF a isMin isMax vL vC vR c false ∧ evalNF a isMin isMax vL vC vR t₂ b)
  | _, _ => False

theorem evalNF_mono {β F : Type*} {a : β} {isMin isMax : Bool}
    {vL₁ vL₂ vC₁ vC₂ vR₁ vR₂ : LocalVal F}
    (hL : vL₁ ≤ vL₂) (hC : vC₁ ≤ vC₂) (hR : vR₁ ≤ vR₂) :
    ∀ {t : Term β F .bool} {b : Bool},
      evalNF a isMin isMax vL₁ vC₁ vR₁ t b → evalNF a isMin isMax vL₂ vC₂ vR₂ t b
  | .tt, _, h => by simpa only [evalNF] using h
  | .ff, _, h => by simpa only [evalNF] using h
  | .char _ .var, _, h => by simpa only [evalNF] using h
  | .isMin .var, _, h => by simpa only [evalNF] using h
  | .isMax .var, _, h => by simpa only [evalNF] using h
  | .call f .var, b, h => by
      simp only [evalNF] at h ⊢
      exact hC f b h
  | .call f (.pred .var), b, h => by
      simp only [evalNF] at h ⊢
      split_ifs at h ⊢
      · exact hC f b h
      · exact hL f b h
  | .call f (.succ .var), b, h => by
      simp only [evalNF] at h ⊢
      split_ifs at h ⊢
      · exact hC f b h
      · exact hR f b h
  | .ite c t₁ t₂, b, h => by
      simp only [evalNF] at h ⊢
      rcases h with ⟨hc, h₁⟩ | ⟨hc, h₂⟩
      · exact Or.inl ⟨evalNF_mono hL hC hR hc, evalNF_mono hL hC hR h₁⟩
      · exact Or.inr ⟨evalNF_mono hL hC hR hc, evalNF_mono hL hC hR h₂⟩
  | .char _ (.pred _), _, h => by simp only [evalNF] at h
  | .char _ (.succ _), _, h => by simp only [evalNF] at h
  | .char _ (.ite _ _ _), _, h => by simp only [evalNF] at h
  | .isMin (.pred _), _, h => by simp only [evalNF] at h
  | .isMin (.succ _), _, h => by simp only [evalNF] at h
  | .isMin (.ite _ _ _), _, h => by simp only [evalNF] at h
  | .isMax (.pred _), _, h => by simp only [evalNF] at h
  | .isMax (.succ _), _, h => by simp only [evalNF] at h
  | .isMax (.ite _ _ _), _, h => by simp only [evalNF] at h
  | .call _ (.pred (.pred _)), _, h => by simp only [evalNF] at h
  | .call _ (.pred (.succ _)), _, h => by simp only [evalNF] at h
  | .call _ (.pred (.ite _ _ _)), _, h => by simp only [evalNF] at h
  | .call _ (.succ (.pred _)), _, h => by simp only [evalNF] at h
  | .call _ (.succ (.succ _)), _, h => by simp only [evalNF] at h
  | .call _ (.succ (.ite _ _ _)), _, h => by simp only [evalNF] at h
  | .call _ (.ite _ _ _), _, h => by simp only [evalNF] at h

theorem evalNF_indep_vR_of_hasNoSucc {β F : Type*} {a : β} {isMin isMax : Bool}
    {vL vC vR₁ vR₂ : LocalVal F} {t : Term β F .bool}
    (hnf : t.IsNormalForm) (hns : t.HasNoSucc) {b : Bool} :
    evalNF a isMin isMax vL vC vR₁ t b ↔ evalNF a isMin isMax vL vC vR₂ t b := by
  induction hnf generalizing b with
  | tt => simp only [evalNF]
  | ff => simp only [evalNF]
  | char => simp only [evalNF]
  | isMin => simp only [evalNF]
  | isMax => simp only [evalNF]
  | callVar => simp only [evalNF]
  | callPred => simp only [evalNF]
  | callSucc f =>
      rw [Term.hasNoSucc_call] at hns
      exact absurd hns Term.not_hasNoSucc_succ
  | ite _ _ _ ihc ih₁ ih₂ =>
      rw [Term.hasNoSucc_ite_iff] at hns
      simp only [evalNF, ihc hns.1, ih₁ hns.2.1, ih₂ hns.2.2]

/-- Local one-step operator for a headless BMRS at a single position. -/
def localStep {β F : Type*} (p : HeadlessBMRS β F) (a : β) (isMin isMax : Bool)
    (vL vC vR : LocalVal F) : LocalVal F :=
  fun f b ↦ evalNF a isMin isMax vL vC vR (p.defs f) b

theorem localStep_mono {β F : Type*} (p : HeadlessBMRS β F) (a : β) (isMin isMax : Bool)
    {vL₁ vL₂ vC₁ vC₂ vR₁ vR₂ : LocalVal F}
    (hL : vL₁ ≤ vL₂) (hC : vC₁ ≤ vC₂) (hR : vR₁ ≤ vR₂) :
    localStep p a isMin isMax vL₁ vC₁ vR₁ ≤ localStep p a isMin isMax vL₂ vC₂ vR₂ :=
  fun _ _ h ↦ evalNF_mono hL hC hR h

theorem localStep_indep_vR_of_isPredBMRS {β F : Type*} {p : HeadlessBMRS β F}
    (hp : p.IsNormalForm) (hpred : p.IsPredBMRS) (a : β) (isMin isMax : Bool)
    (vL vC vR₁ vR₂ : LocalVal F) :
    localStep p a isMin isMax vL vC vR₁ = localStep p a isMin isMax vL vC vR₂ := by
  funext f b
  exact propext (evalNF_indep_vR_of_hasNoSucc
    (HeadlessBMRS.isNormalForm_iff.mp hp f) (HeadlessBMRS.isPredBMRS_iff.mp hpred f))

/-! ## Global fixed-point semantics vs. big-step `Eval` -/

/-- Global one-step operator on a string `s`. -/
def globalStep {β F : Type*} (p : HeadlessBMRS β F) (s : List β) :
    (Fin s.length → LocalVal F) →o (Fin s.length → LocalVal F) where
  toFun V x :=
    localStep p (s[x.val]'x.isLt) (strMin s x) (strMax s x)
      (V (strPred s x)) (V x) (V (strSucc s x))
  monotone' _ _ h _ := localStep_mono p _ _ _ (h _) (h _) (h _)

/-- Least fixed point of `globalStep p s`. -/
def globalLfp {β F : Type*} (p : HeadlessBMRS β F) (s : List β) : Fin s.length → LocalVal F :=
  (globalStep p s).lfp

private theorem evalN_to_evalNF_globalLfp {β F : Type*} {p : HeadlessBMRS β F}
    (hp : p.IsNormalForm) {s : List β} (n : ℕ) :
    ∀ {x : Fin s.length} {t : Term β F .bool} (_ : t.IsNormalForm) {b : Bool},
      EvalN p s n x t b →
        evalNF (s[x.val]'x.isLt) (strMin s x) (strMax s x)
          (globalLfp p s (strPred s x)) (globalLfp p s x) (globalLfp p s (strSucc s x)) t b := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x t hnf b hev
    cases hnf with
    | tt =>
        cases hev
        simp only [evalNF]
    | ff =>
        cases hev
        simp only [evalNF]
    | char σ =>
        cases hev with
        | charTrue hv hch =>
            cases hv
            simp only [evalNF]
            exact Or.inl ⟨hch, trivial⟩
        | charFalse hv hne =>
            cases hv
            simp only [evalNF]
            exact Or.inr ⟨hne, trivial⟩
    | isMin =>
        cases hev with
        | isMin hv =>
            cases hv
            simp only [evalNF]
    | isMax =>
        cases hev with
        | isMax hv =>
            cases hv
            simp only [evalNF]
    | callVar f =>
        cases hev with
        | call hv hdef =>
            cases hv
            have hstep := ih _ (Nat.lt_succ_self _) (HeadlessBMRS.isNormalForm_iff.mp hp f) hdef
            have hfix : globalStep p s (globalLfp p s) = globalLfp p s :=
              OrderHom.map_lfp (globalStep p s)
            simp only [evalNF]
            rw [← hfix]
            exact hstep
    | callPred f =>
        cases hev with
        | call hv hdef =>
            cases hv with
            | pred hv' =>
                cases hv'
                have hstep := ih _ (Nat.lt_succ_self _)
                  (HeadlessBMRS.isNormalForm_iff.mp hp f) hdef
                have hfix : globalStep p s (globalLfp p s) = globalLfp p s :=
                  OrderHom.map_lfp (globalStep p s)
                have hg : globalLfp p s (strPred s x) f b := by
                  rw [← hfix]
                  exact hstep
                simp only [evalNF]
                split_ifs with hmin
                · have hpeq : strPred s x = x := by
                    ext
                    simp only [strPred_val]
                    have hx0 : x.val = 0 := strMin_eq_true_iff.mp hmin
                    simp [hx0]
                  rwa [hpeq] at hg
                · exact hg
    | callSucc f =>
        cases hev with
        | call hv hdef =>
            cases hv with
            | succ hv' =>
                cases hv'
                have hstep := ih _ (Nat.lt_succ_self _)
                  (HeadlessBMRS.isNormalForm_iff.mp hp f) hdef
                have hfix : globalStep p s (globalLfp p s) = globalLfp p s :=
                  OrderHom.map_lfp (globalStep p s)
                have hg : globalLfp p s (strSucc s x) f b := by
                  rw [← hfix]
                  exact hstep
                simp only [evalNF]
                split_ifs with hmax
                · have hseq : strSucc s x = x := by
                    ext
                    simp only [strSucc_val]
                    have hxm : x.val + 1 = s.length := strMax_eq_true_iff.mp hmax
                    have : ¬ x.val + 1 < s.length := by omega
                    simp [this]
                  rwa [hseq] at hg
                · exact hg
    | ite hc h₁ h₂ =>
        simp only [evalNF]
        cases hev with
        | iteTrue hc' h₁' =>
            exact Or.inl ⟨ih _ (Nat.lt_succ_self _) hc hc', ih _ (Nat.lt_succ_self _) h₁ h₁'⟩
        | iteFalse hc' h₂' =>
            exact Or.inr ⟨ih _ (Nat.lt_succ_self _) hc hc', ih _ (Nat.lt_succ_self _) h₂ h₂'⟩

private theorem evalNF_to_eval_of_call {β F : Type*} {p : HeadlessBMRS β F} {s : List β}
    {x : Fin s.length} {t : Term β F .bool} (hnf : t.IsNormalForm) {b : Bool}
    (h : evalNF (s[x.val]'x.isLt) (strMin s x) (strMax s x)
      (fun f b ↦ p.Eval s (strPred s x) (.call f .var) b)
      (fun f b ↦ p.Eval s x (.call f .var) b)
      (fun f b ↦ p.Eval s (strSucc s x) (.call f .var) b) t b) :
    p.Eval s x t b := by
  induction hnf generalizing b with
  | tt =>
      simp only [evalNF] at h
      subst h
      exact .tt x
  | ff =>
      simp only [evalNF] at h
      subst h
      exact .ff x
  | char σ =>
      simp only [evalNF] at h
      rcases h with ⟨hch, rfl⟩ | ⟨hne, rfl⟩
      · exact .charTrue (.var x) hch
      · exact .charFalse (.var x) hne
  | isMin =>
      simp only [evalNF] at h
      subst h
      exact .isMin (.var x)
  | isMax =>
      simp only [evalNF] at h
      subst h
      exact .isMax (.var x)
  | callVar f =>
      simp only [evalNF] at h
      exact h
  | callPred f =>
      simp only [evalNF] at h
      have hcall : p.Eval s (strPred s x) (.call f .var) b := by
        split_ifs at h with hmin
        · have hpeq : strPred s x = x := by
            ext
            simp only [strPred_val]
            have hx0 : x.val = 0 := strMin_eq_true_iff.mp hmin
            simp [hx0]
          rwa [hpeq]
        · exact h
      cases hcall with
      | call hv hdef =>
          cases hv
          exact .call (.pred (.var x)) hdef
  | callSucc f =>
      simp only [evalNF] at h
      have hcall : p.Eval s (strSucc s x) (.call f .var) b := by
        split_ifs at h with hmax
        · have hseq : strSucc s x = x := by
            ext
            simp only [strSucc_val]
            have hxm : x.val + 1 = s.length := strMax_eq_true_iff.mp hmax
            have : ¬ x.val + 1 < s.length := by omega
            simp [this]
          rwa [hseq]
        · exact h
      cases hcall with
      | call hv hdef =>
          cases hv
          exact .call (.succ (.var x)) hdef
  | ite _ _ _ ihc ih₁ ih₂ =>
      simp only [evalNF] at h
      rcases h with ⟨hc, h₁⟩ | ⟨hc, h₂⟩
      · exact .iteTrue (ihc hc) (ih₁ h₁)
      · exact .iteFalse (ihc hc) (ih₂ h₂)

/-- Fundamental fixed-point characterization for normal-form BMRS: `Eval` of `f(x)` agrees with
`globalLfp`. -/
theorem eval_call_iff_globalLfp {β F : Type*} {p : HeadlessBMRS β F} (hp : p.IsNormalForm)
    {s : List β} {x : Fin s.length} {f : F} {b : Bool} :
    p.Eval s x (.call f .var) b ↔ globalLfp p s x f b := by
  constructor
  · intro hev
    rcases eval_iff_exists_evalN.mp hev with ⟨n, hn⟩
    have h := evalN_to_evalNF_globalLfp hp n (.callVar f) hn
    simpa only [evalNF] using h
  · intro hg
    let E : Fin s.length → LocalVal F := fun y g c ↦ p.Eval s y (.call g .var) c
    have hle : globalLfp p s ≤ E := by
      apply OrderHom.lfp_le
      intro y g c hstep
      exact .call (.var y)
        (evalNF_to_eval_of_call (HeadlessBMRS.isNormalForm_iff.mp hp g) hstep)
    exact hle x f b hg

/-! ## Prefix crossing profiles via Bekić's Lemma -/

/-- One-step operator on a prefix `u` with external right-boundary oracle `rVal` (treating the
rightmost position of `u` as non-maximal with right neighbor `rVal`). -/
def prefixStep {β F : Type*} (p : HeadlessBMRS β F) (u : List β) (rVal : LocalVal F) :
    (Fin u.length → LocalVal F) →o (Fin u.length → LocalVal F) where
  toFun V x :=
    localStep p (u[x.val]'x.isLt) (strMin u x) false
      (V (strPred u x)) (V x)
      (if h : x.val + 1 < u.length then V ⟨x.val + 1, h⟩ else rVal)
  monotone' _ _ hV x := by
    refine localStep_mono p _ _ _ (hV _) (hV _) ?_
    split_ifs
    · exact hV _
    · exact le_rfl

/-- Least fixed point of `prefixStep p u rVal`, monotone in the right-boundary oracle `rVal`. -/
def prefixLfp {β F : Type*} (p : HeadlessBMRS β F) (u : List β) :
    LocalVal F →o (Fin u.length → LocalVal F) where
  toFun rVal := (prefixStep p u rVal).lfp
  monotone' r₁ r₂ hr := by
    apply OrderHom.lfp_le
    have hmono : prefixStep p u r₁ ((prefixStep p u r₂).lfp) ≤
        prefixStep p u r₂ ((prefixStep p u r₂).lfp) := by
      intro x
      refine localStep_mono p _ _ _ le_rfl le_rfl ?_
      split_ifs
      · exact le_rfl
      · exact hr
    exact le_trans hmono (OrderHom.map_lfp (prefixStep p u r₂)).le

/-- Crossing profile of a nonempty prefix `u`: maps a right-boundary oracle `rVal` to the local
valuation at the rightmost position of `u`. -/
def profile {β F : Type*} (p : HeadlessBMRS β F) (u : List β) (hu : 0 < u.length) :
    LocalVal F →o LocalVal F where
  toFun rVal := prefixLfp p u rVal ⟨u.length - 1, by omega⟩
  monotone' _ _ h := (prefixLfp p u).monotone h _

/-- Crossing profile of a single-character prefix `[a]`. -/
def profileInit {β F : Type*} (p : HeadlessBMRS β F) (a : β) : LocalVal F →o LocalVal F where
  toFun rVal :=
    (⟨fun v ↦ localStep p a true false v v rVal,
      fun _ _ h ↦ localStep_mono p a true false h h le_rfl⟩ : LocalVal F →o LocalVal F).lfp
  monotone' r₁ r₂ hr := by
    apply OrderHom.lfp_le
    exact le_trans (localStep_mono p a true false le_rfl le_rfl hr)
      (OrderHom.map_lfp (⟨fun v ↦ localStep p a true false v v r₂,
        fun _ _ h ↦ localStep_mono p a true false h h le_rfl⟩ : LocalVal F →o LocalVal F)).le

/-- Inductive step updating a crossing profile `P` upon appending character `a`. -/
def profileStep {β F : Type*} (p : HeadlessBMRS β F) (P : LocalVal F →o LocalVal F) (a : β) :
    LocalVal F →o LocalVal F where
  toFun rVal :=
    (⟨fun v ↦ localStep p a false false (P v) v rVal,
      fun _ _ h ↦ localStep_mono p a false false (P.monotone h) h le_rfl⟩ :
      LocalVal F →o LocalVal F).lfp
  monotone' r₁ r₂ hr := by
    apply OrderHom.lfp_le
    exact le_trans (localStep_mono p a false false le_rfl le_rfl hr)
      (OrderHom.map_lfp (⟨fun v ↦ localStep p a false false (P v) v r₂,
        fun _ _ h ↦ localStep_mono p a false false (P.monotone h) h le_rfl⟩ :
        LocalVal F →o LocalVal F)).le

/-- Global valuation of a single-character string `[a]` at its unique index `0`. -/
def endValSingleton {β F : Type*} (p : HeadlessBMRS β F) (a : β) : LocalVal F :=
  (⟨fun v ↦ localStep p a true true v v v,
    fun _ _ h ↦ localStep_mono p a true true h h h⟩ : LocalVal F →o LocalVal F).lfp

/-- Global valuation at the last index of `u ++ [a]` given the crossing profile `P` of `u`. -/
def endValStep {β F : Type*} (p : HeadlessBMRS β F) (P : LocalVal F →o LocalVal F) (a : β) :
    LocalVal F :=
  (⟨fun v ↦ localStep p a false true (P v) v v,
    fun _ _ h ↦ localStep_mono p a false true (P.monotone h) h h⟩ : LocalVal F →o LocalVal F).lfp

private def finOneOrderIso (L : Type*) [Preorder L] : (Fin 1 → L) ≃o L where
  toFun V := V 0
  invFun v _ := v
  left_inv V := by
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    rw [hi]
  right_inv _ := rfl
  map_rel_iff' := by
    intro V W
    constructor
    · intro h i
      have hi : i = 0 := Subsingleton.elim i 0
      rw [hi]
      exact h
    · intro h
      exact h 0

theorem profile_singleton {β F : Type*} (p : HeadlessBMRS β F) (a : β) :
    profile p [a] (by simp) = profileInit p a := by
  ext rVal f b
  let e := finOneOrderIso (LocalVal F)
  have hlfp := lfp_conj_orderIso e (prefixStep p [a] rVal)
  have hconj : e.toOrderEmbedding.toOrderHom.comp
      ((prefixStep p [a] rVal).comp e.symm.toOrderEmbedding.toOrderHom) =
      ⟨fun v ↦ localStep p a true false v v rVal,
        fun _ _ h ↦ localStep_mono p a true false h h le_rfl⟩ := by
    ext v f' b'
    have hmin0 : strMin [a] 0 = true := strMin_eq_true_iff.mpr rfl
    simp [e, finOneOrderIso, prefixStep, hmin0]
    rfl
  change (e (prefixLfp p [a] rVal)) f b ↔ (profileInit p a rVal) f b
  rw [show prefixLfp p [a] rVal = (prefixStep p [a] rVal).lfp from rfl, hlfp, hconj]
  rfl

theorem globalLfp_singleton {β F : Type*} (p : HeadlessBMRS β F) (a : β) :
    globalLfp p [a] ⟨0, by simp⟩ = endValSingleton p a := by
  let e := finOneOrderIso (LocalVal F)
  have hlfp := lfp_conj_orderIso e (globalStep p [a])
  have hconj : e.toOrderEmbedding.toOrderHom.comp
      ((globalStep p [a]).comp e.symm.toOrderEmbedding.toOrderHom) =
      ⟨fun v ↦ localStep p a true true v v v,
        fun _ _ h ↦ localStep_mono p a true true h h h⟩ := by
    ext v f' b'
    have hmin0 : strMin [a] 0 = true := strMin_eq_true_iff.mpr rfl
    have hmax0 : strMax [a] 0 = true := strMax_eq_true_iff.mpr rfl
    simp [e, finOneOrderIso, globalStep, hmin0, hmax0]
    rfl
  change e (globalLfp p [a]) = endValSingleton p a
  rw [show globalLfp p [a] = (globalStep p [a]).lfp from rfl, hlfp, hconj]
  rfl

/-- Length cast equivalence `Fin (u ++ [a]).length ≃o (Fin u.length → L) × L`. -/
private def appendSnocOrderIso {β : Type*} (u : List β) (a : β) (L : Type*) [Preorder L] :
    (Fin (u ++ [a]).length → L) ≃o (Fin u.length → L) × L :=
  let hlen : (u ++ [a]).length = u.length + 1 := by simp
  let ecast : (Fin (u ++ [a]).length → L) ≃o (Fin (u.length + 1) → L) :=
    { toFun := fun V i ↦ V (Fin.cast hlen.symm i)
      invFun := fun W j ↦ W (Fin.cast hlen j)
      left_inv := fun V ↦ by funext j; simp
      right_inv := fun W ↦ by funext i; simp
      map_rel_iff' := by
        intro V W
        constructor
        · intro h j; simpa using h (Fin.cast hlen j)
        · intro h i; exact h (Fin.cast hlen.symm i) }
  ecast.trans (finSnocOrderIso u.length L)

private theorem prefixLfp_append_singleton_pair {β F : Type*} (p : HeadlessBMRS β F)
    (u : List β) (hu : 0 < u.length) (a : β) (rVal : LocalVal F) :
    appendSnocOrderIso u a (LocalVal F) (prefixLfp p (u ++ [a]) rVal) =
      (prefixLfp p u (profileStep p (profile p u hu) a rVal),
        profileStep p (profile p u hu) a rVal) := by
  let e := appendSnocOrderIso u a (LocalVal F)
  have hlfp := lfp_conj_orderIso e (prefixStep p (u ++ [a]) rVal)
  let F₁ : (Fin u.length → LocalVal F) × LocalVal F →o (Fin u.length → LocalVal F) :=
    ⟨fun q ↦ prefixStep p u q.2 q.1, fun _ _ h x ↦ by
      refine localStep_mono p _ _ _ (h.1 _) (h.1 _) ?_
      split_ifs
      · exact h.1 _
      · exact h.2⟩
  let F₂ : (Fin u.length → LocalVal F) × LocalVal F →o LocalVal F :=
    ⟨fun q ↦ localStep p a false false (q.1 ⟨u.length - 1, by omega⟩) q.2 rVal,
      fun _ _ h ↦ localStep_mono p a false false (h.1 _) h.2 le_rfl⟩
  let Fprod : (Fin u.length → LocalVal F) × LocalVal F →o
      (Fin u.length → LocalVal F) × LocalVal F :=
    ⟨fun q ↦ (F₁ q, F₂ q), fun _ _ h ↦ ⟨F₁.monotone h, F₂.monotone h⟩⟩
  have hconj : e.toOrderEmbedding.toOrderHom.comp
      ((prefixStep p (u ++ [a]) rVal).comp e.symm.toOrderEmbedding.toOrderHom) =
      Fprod := by
    apply OrderHom.ext
    funext q
    apply Prod.ext
    · funext i f b
      have hi : i.val < u.length := i.isLt
      have hch : (u ++ [a])[i.val]'(by simp; omega) = u[i.val]'hi :=
        List.getElem_append_left hi
      have hmin : strMin (u ++ [a]) ⟨i.val, by simp; omega⟩ = strMin u i :=
        Bool.eq_iff_iff.mpr (by rw [strMin_eq_true_iff, strMin_eq_true_iff])
      have hpred : (strPred (u ++ [a]) ⟨i.val, by simp; omega⟩).val = (strPred u i).val := by
        simp [strPred_val]
      have hpred_lt : (strPred (u ++ [a]) ⟨i.val, by simp; omega⟩).val < u.length := by
        rw [hpred]; exact (strPred u i).isLt
      have hsucc_lt : i.val + 1 < (u ++ [a]).length := by simp
      change localStep p ((u ++ [a])[i.val]'(by simp; omega))
        (strMin (u ++ [a]) ⟨i.val, by simp; omega⟩) false
        (if h : (strPred (u ++ [a]) ⟨i.val, by simp; omega⟩).val < u.length then
          q.1 ⟨(strPred (u ++ [a]) ⟨i.val, by simp; omega⟩).val, h⟩ else q.2)
        (if h : i.val < u.length then q.1 ⟨i.val, h⟩ else q.2)
        (if h : i.val + 1 < (u ++ [a]).length then
          (if h' : i.val + 1 < u.length then q.1 ⟨i.val + 1, h'⟩ else q.2) else rVal) f b =
        localStep p (u[i.val]'hi) (strMin u i) false (q.1 (strPred u i)) (q.1 i)
          (if h' : i.val + 1 < u.length then q.1 ⟨i.val + 1, h'⟩ else q.2) f b
      have hpred_fin : (⟨(strPred (u ++ [a]) ⟨i.val, by simp; omega⟩).val, hpred_lt⟩ :
          Fin u.length) = strPred u i := Fin.ext hpred
      simp only [hch, hmin, hpred_lt, hi, hsucc_lt, ↓reduceDIte, hpred_fin]
    · funext f b
      have hch : (u ++ [a])[u.length]'(by simp) = a := by
        rw [List.getElem_append_right (le_refl _)]
        simp
      have hmin : strMin (u ++ [a]) ⟨u.length, by simp⟩ = false :=
        strMin_eq_false_iff.mpr (by omega)
      have hpred : (strPred (u ++ [a]) ⟨u.length, by simp⟩).val = u.length - 1 := by
        simp [strPred_val]
      have hpred_lt : (strPred (u ++ [a]) ⟨u.length, by simp⟩).val < u.length := by omega
      have hnot_lt : ¬ u.length < u.length := Nat.lt_irrefl _
      have hnot_succ : ¬ u.length + 1 < (u ++ [a]).length := by simp
      change localStep p ((u ++ [a])[u.length]'(by simp))
        (strMin (u ++ [a]) ⟨u.length, by simp⟩) false
        (if h : (strPred (u ++ [a]) ⟨u.length, by simp⟩).val < u.length then
          q.1 ⟨(strPred (u ++ [a]) ⟨u.length, by simp⟩).val, h⟩ else q.2)
        (if h : u.length < u.length then q.1 ⟨u.length, h⟩ else q.2)
        (if h : u.length + 1 < (u ++ [a]).length then
          (if h' : u.length + 1 < u.length then q.1 ⟨u.length + 1, h'⟩ else q.2) else rVal)
        f b =
        localStep p a false false (q.1 ⟨u.length - 1, by omega⟩) q.2 rVal f b
      have hpred_fin : (⟨(strPred (u ++ [a]) ⟨u.length, by simp⟩).val, hpred_lt⟩ :
          Fin u.length) = ⟨u.length - 1, by omega⟩ := Fin.ext hpred
      simp only [hch, hmin, hpred_lt, hnot_lt, hnot_succ, ↓reduceDIte, hpred_fin]
  have hbek := bekic_lfp F₁ F₂
  change e (prefixStep p (u ++ [a]) rVal).lfp = _
  rw [hlfp, hconj]
  exact hbek

theorem profile_append_singleton {β F : Type*} (p : HeadlessBMRS β F)
    (u : List β) (hu : 0 < u.length) (a : β) :
    profile p (u ++ [a]) (by simp) = profileStep p (profile p u hu) a := by
  ext rVal f b
  have hpair := congrArg Prod.snd (prefixLfp_append_singleton_pair p u hu a rVal)
  have hlast : (⟨(u ++ [a]).length - 1, by simp⟩ : Fin (u ++ [a]).length) =
      Fin.cast (by simp : u.length + 1 = (u ++ [a]).length) (Fin.last u.length) := by
    ext; simp [Fin.last]
  change (prefixLfp p (u ++ [a]) rVal ⟨(u ++ [a]).length - 1, by simp⟩) f b ↔ _
  rw [hlast]
  exact Iff.of_eq (congrFun (congrFun hpair f) b)

theorem prefixLfp_append_singleton_left {β F : Type*} (p : HeadlessBMRS β F)
    (u : List β) (hu : 0 < u.length) (a : β) (rVal : LocalVal F) (i : Fin u.length) :
    prefixLfp p (u ++ [a]) rVal ⟨i.val, by simp; omega⟩ =
      prefixLfp p u (prefixLfp p (u ++ [a]) rVal ⟨u.length, by simp⟩) i := by
  have h1 := congrArg Prod.fst (prefixLfp_append_singleton_pair p u hu a rVal)
  have h2 := congrArg Prod.snd (prefixLfp_append_singleton_pair p u hu a rVal)
  have hleft := congrFun h1 i
  have hidx1 : Fin.cast (by simp : u.length + 1 = (u ++ [a]).length) i.castSucc =
      ⟨i.val, by simp; omega⟩ := by ext; simp
  have hidx2 : Fin.cast (by simp : u.length + 1 = (u ++ [a]).length) (Fin.last u.length) =
      ⟨u.length, by simp⟩ := by ext; simp [Fin.last]
  change prefixLfp p (u ++ [a]) rVal (Fin.cast _ i.castSucc) = _ at hleft
  change prefixLfp p (u ++ [a]) rVal (Fin.cast _ (Fin.last u.length)) = _ at h2
  rw [hidx1] at hleft
  rw [hidx2] at h2
  rw [hleft, h2]

private theorem globalLfp_append_singleton_pair {β F : Type*} (p : HeadlessBMRS β F)
    (u : List β) (hu : 0 < u.length) (a : β) :
    appendSnocOrderIso u a (LocalVal F) (globalLfp p (u ++ [a])) =
      (prefixLfp p u (endValStep p (profile p u hu) a),
        endValStep p (profile p u hu) a) := by
  let e := appendSnocOrderIso u a (LocalVal F)
  have hlfp := lfp_conj_orderIso e (globalStep p (u ++ [a]))
  let F₁ : (Fin u.length → LocalVal F) × LocalVal F →o (Fin u.length → LocalVal F) :=
    ⟨fun q ↦ prefixStep p u q.2 q.1, fun _ _ h x ↦ by
      refine localStep_mono p _ _ _ (h.1 _) (h.1 _) ?_
      split_ifs
      · exact h.1 _
      · exact h.2⟩
  let F₂ : (Fin u.length → LocalVal F) × LocalVal F →o LocalVal F :=
    ⟨fun q ↦ localStep p a false true (q.1 ⟨u.length - 1, by omega⟩) q.2 q.2,
      fun _ _ h ↦ localStep_mono p a false true (h.1 _) h.2 h.2⟩
  let Fprod : (Fin u.length → LocalVal F) × LocalVal F →o
      (Fin u.length → LocalVal F) × LocalVal F :=
    ⟨fun q ↦ (F₁ q, F₂ q), fun _ _ h ↦ ⟨F₁.monotone h, F₂.monotone h⟩⟩
  have hconj : e.toOrderEmbedding.toOrderHom.comp
      ((globalStep p (u ++ [a])).comp e.symm.toOrderEmbedding.toOrderHom) =
      Fprod := by
    apply OrderHom.ext
    funext q
    apply Prod.ext
    · funext i f b
      have hi : i.val < u.length := i.isLt
      have hch : (u ++ [a])[i.val]'(by simp; omega) = u[i.val]'hi :=
        List.getElem_append_left hi
      have hmin : strMin (u ++ [a]) ⟨i.val, by simp; omega⟩ = strMin u i :=
        Bool.eq_iff_iff.mpr (by rw [strMin_eq_true_iff, strMin_eq_true_iff])
      have hmax : strMax (u ++ [a]) ⟨i.val, by simp; omega⟩ = false :=
        strMax_eq_false_iff.mpr (by simp)
      have hpred : (strPred (u ++ [a]) ⟨i.val, by simp; omega⟩).val = (strPred u i).val := by
        simp [strPred_val]
      have hpred_lt : (strPred (u ++ [a]) ⟨i.val, by simp; omega⟩).val < u.length := by
        rw [hpred]; exact (strPred u i).isLt
      have hsucc : (strSucc (u ++ [a]) ⟨i.val, by simp; omega⟩).val = i.val + 1 := by
        simp only [strSucc_val, List.length_append, List.length_singleton]
        have : i.val + 1 < u.length + 1 := by omega
        simp [this]
      change localStep p ((u ++ [a])[i.val]'(by simp; omega))
        (strMin (u ++ [a]) ⟨i.val, by simp; omega⟩)
        (strMax (u ++ [a]) ⟨i.val, by simp; omega⟩)
        (if h : (strPred (u ++ [a]) ⟨i.val, by simp; omega⟩).val < u.length then
          q.1 ⟨(strPred (u ++ [a]) ⟨i.val, by simp; omega⟩).val, h⟩ else q.2)
        (if h : i.val < u.length then q.1 ⟨i.val, h⟩ else q.2)
        (if h : (strSucc (u ++ [a]) ⟨i.val, by simp; omega⟩).val < u.length then
          q.1 ⟨(strSucc (u ++ [a]) ⟨i.val, by simp; omega⟩).val, h⟩ else q.2) f b =
        localStep p (u[i.val]'hi) (strMin u i) false (q.1 (strPred u i)) (q.1 i)
          (if h' : i.val + 1 < u.length then q.1 ⟨i.val + 1, h'⟩ else q.2) f b
      have hpred_fin : (⟨(strPred (u ++ [a]) ⟨i.val, by simp; omega⟩).val, hpred_lt⟩ :
          Fin u.length) = strPred u i := Fin.ext hpred
      simp only [hch, hmin, hmax, hpred_lt, hi, hsucc, ↓reduceDIte, hpred_fin]
    · funext f b
      have hch : (u ++ [a])[u.length]'(by simp) = a := by
        rw [List.getElem_append_right (le_refl _)]
        simp
      have hmin : strMin (u ++ [a]) ⟨u.length, by simp⟩ = false :=
        strMin_eq_false_iff.mpr (by omega)
      have hmax : strMax (u ++ [a]) ⟨u.length, by simp⟩ = true :=
        strMax_eq_true_iff.mpr (by simp)
      have hpred : (strPred (u ++ [a]) ⟨u.length, by simp⟩).val = u.length - 1 := by
        simp [strPred_val]
      have hpred_lt : (strPred (u ++ [a]) ⟨u.length, by simp⟩).val < u.length := by omega
      have hsucc : (strSucc (u ++ [a]) ⟨u.length, by simp⟩).val = u.length := by
        simp [strSucc_val]
      have hnot_lt : ¬ u.length < u.length := Nat.lt_irrefl _
      change localStep p ((u ++ [a])[u.length]'(by simp))
        (strMin (u ++ [a]) ⟨u.length, by simp⟩)
        (strMax (u ++ [a]) ⟨u.length, by simp⟩)
        (if h : (strPred (u ++ [a]) ⟨u.length, by simp⟩).val < u.length then
          q.1 ⟨(strPred (u ++ [a]) ⟨u.length, by simp⟩).val, h⟩ else q.2)
        (if h : u.length < u.length then q.1 ⟨u.length, h⟩ else q.2)
        (if h : (strSucc (u ++ [a]) ⟨u.length, by simp⟩).val < u.length then
          q.1 ⟨(strSucc (u ++ [a]) ⟨u.length, by simp⟩).val, h⟩ else q.2) f b =
        localStep p a false true (q.1 ⟨u.length - 1, by omega⟩) q.2 q.2 f b
      have hpred_fin : (⟨(strPred (u ++ [a]) ⟨u.length, by simp⟩).val, hpred_lt⟩ :
          Fin u.length) = ⟨u.length - 1, by omega⟩ := Fin.ext hpred
      simp only [hch, hmin, hmax, hpred_lt, hsucc, hnot_lt, ↓reduceDIte, hpred_fin]
  have hbek := bekic_lfp F₁ F₂
  change e (globalStep p (u ++ [a])).lfp = _
  rw [hlfp, hconj]
  exact hbek

theorem globalLfp_append_singleton_last {β F : Type*} (p : HeadlessBMRS β F)
    (u : List β) (hu : 0 < u.length) (a : β) :
    globalLfp p (u ++ [a]) ⟨u.length, by simp⟩ = endValStep p (profile p u hu) a := by
  have h2 := congrArg Prod.snd (globalLfp_append_singleton_pair p u hu a)
  have hidx : Fin.cast (by simp : u.length + 1 = (u ++ [a]).length) (Fin.last u.length) =
      ⟨u.length, by simp⟩ := by ext; simp [Fin.last]
  change globalLfp p (u ++ [a]) (Fin.cast _ (Fin.last u.length)) = _ at h2
  rwa [hidx] at h2

theorem globalLfp_append_singleton_left {β F : Type*} (p : HeadlessBMRS β F)
    (u : List β) (hu : 0 < u.length) (a : β) (i : Fin u.length) :
    globalLfp p (u ++ [a]) ⟨i.val, by simp; omega⟩ =
      prefixLfp p u (globalLfp p (u ++ [a]) ⟨u.length, by simp⟩) i := by
  have h1 := congrArg Prod.fst (globalLfp_append_singleton_pair p u hu a)
  have h2 := congrArg Prod.snd (globalLfp_append_singleton_pair p u hu a)
  have hleft := congrFun h1 i
  have hidx1 : Fin.cast (by simp : u.length + 1 = (u ++ [a]).length) i.castSucc =
      ⟨i.val, by simp; omega⟩ := by ext; simp
  have hidx2 : Fin.cast (by simp : u.length + 1 = (u ++ [a]).length) (Fin.last u.length) =
      ⟨u.length, by simp⟩ := by ext; simp [Fin.last]
  change globalLfp p (u ++ [a]) (Fin.cast _ i.castSucc) = _ at hleft
  change globalLfp p (u ++ [a]) (Fin.cast _ (Fin.last u.length)) = _ at h2
  rw [hidx1] at hleft
  rw [hidx2] at h2
  rw [hleft, h2]

private theorem prefixLfp_append_left {β F : Type*} (p : HeadlessBMRS β F)
    (u w : List β) (hu : 0 < u.length) (hw : 0 < w.length) (rVal : LocalVal F) (i : Fin u.length) :
    prefixLfp p (u ++ w) rVal ⟨i.val, by simp; omega⟩ =
      prefixLfp p u (prefixLfp p (u ++ w) rVal ⟨u.length, by simp; omega⟩) i := by
  induction w using List.reverseRecOn generalizing rVal with
  | nil => simp at hw
  | append_singleton w' b ih =>
      by_cases hw' : 0 < w'.length
      · have hstep_i := prefixLfp_append_singleton_left p (u ++ w') (by simp; omega) b rVal
          ⟨i.val, by simp; omega⟩
        have hstep_u := prefixLfp_append_singleton_left p (u ++ w') (by simp; omega) b rVal
          ⟨u.length, by simp; omega⟩
        have hih := ih hw' (prefixLfp p ((u ++ w') ++ [b]) rVal ⟨(u ++ w').length, by simp⟩)
        have hassoc : u ++ (w' ++ [b]) = (u ++ w') ++ [b] := (List.append_assoc u w' [b]).symm
        have hcast : ∀ (s₁ s₂ : List β) (hs : s₁ = s₂) (k : ℕ) (hk₁ : k < s₁.length)
            (hk₂ : k < s₂.length),
            prefixLfp p s₁ rVal ⟨k, hk₁⟩ = prefixLfp p s₂ rVal ⟨k, hk₂⟩ := by
          rintro _ _ rfl _ _ _; rfl
        rw [hcast _ _ hassoc i.val _ (by simp; omega), hstep_i, hih]
        have hmid : prefixLfp p (u ++ w')
            (prefixLfp p ((u ++ w') ++ [b]) rVal ⟨(u ++ w').length, by simp⟩)
            ⟨u.length, by simp; omega⟩ =
            prefixLfp p (u ++ (w' ++ [b])) rVal ⟨u.length, by simp⟩ := by
          rw [← hstep_u]
          exact (hcast _ _ hassoc u.length (by simp) (by simp)).symm
        rw [hmid]
      · have hw'nil : w' = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hw'nil
        simpa using prefixLfp_append_singleton_left p u hu b rVal i

/-- Global-to-profile relation: for every non-last index `k` of `s`, the valuation at `k` equals
the crossing profile of `s.take (k + 1)` applied to the valuation at `k + 1`. -/
theorem globalLfp_eq_profile_next {β F : Type*} (p : HeadlessBMRS β F)
    (s : List β) {k : ℕ} (hk : k + 1 < s.length) :
    globalLfp p s ⟨k, by omega⟩ =
      profile p (s.take (k + 1)) (by simp; omega) (globalLfp p s ⟨k + 1, hk⟩) := by
  let u := s.take (k + 1)
  let w := s.drop (k + 1)
  have hu_len : u.length = k + 1 := by simp [u]; omega
  have hu : 0 < u.length := by omega
  have hw : 0 < w.length := by simp [w]; omega
  have hs : u ++ w = s := List.take_append_drop (k + 1) s
  have hcast : ∀ (s₁ s₂ : List β) (heq : s₁ = s₂) (j : ℕ) (hj₁ : j < s₁.length)
      (hj₂ : j < s₂.length),
      globalLfp p s₁ ⟨j, hj₁⟩ = globalLfp p s₂ ⟨j, hj₂⟩ := by
    rintro _ _ rfl _ _ _; rfl
  have haux : ∀ (w' : List β) (hw' : 0 < w'.length),
      globalLfp p (u ++ w') ⟨k, by simp [hu_len]; omega⟩ =
        profile p u hu (globalLfp p (u ++ w') ⟨u.length, by simp [hw']⟩) := by
    intro w' hw'
    cases w' using List.reverseRecOn with
    | nil => simp at hw'
    | append_singleton w₀ b =>
        by_cases hw₀ : 0 < w₀.length
        · have hassoc : u ++ (w₀ ++ [b]) = (u ++ w₀) ++ [b] := (List.append_assoc u w₀ [b]).symm
          have h1 := globalLfp_append_singleton_left p (u ++ w₀) (by simp; omega) b
            ⟨k, by simp; omega⟩
          have h2 := globalLfp_append_singleton_left p (u ++ w₀) (by simp; omega) b
            ⟨u.length, by simp; omega⟩
          have h3 := prefixLfp_append_left p u w₀ hu hw₀
            (globalLfp p ((u ++ w₀) ++ [b]) ⟨(u ++ w₀).length, by simp⟩) ⟨k, by omega⟩
          rw [hcast _ _ hassoc k _ (by simp; omega), h1, h3]
          have hidx : (⟨k, by omega⟩ : Fin u.length) = ⟨u.length - 1, by omega⟩ := by
            apply Fin.ext; simp [hu_len]
          rw [hidx]
          change profile p u hu _ = profile p u hu _
          congr 1
          rw [← h2]
          exact (hcast _ _ hassoc u.length (by simp) (by simp)).symm
        · have hw₀nil : w₀ = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hw₀nil
          have h1 := globalLfp_append_singleton_left p u hu b ⟨k, by omega⟩
          have hidx : (⟨k, by omega⟩ : Fin u.length) = ⟨u.length - 1, by omega⟩ := by
            apply Fin.ext; simp [hu_len]
          simp only [List.nil_append]
          rw [h1, hidx]
          rfl
  have hres := haux w hw
  rw [hcast _ _ hs k (by simp; omega) (by omega)] at hres
  rw [hres]
  congr 1
  have h2 := hcast _ _ hs u.length (by simp; omega) (by omega)
  have hidx : (⟨u.length, by omega⟩ : Fin s.length) = ⟨k + 1, hk⟩ := Fin.ext hu_len
  rwa [hidx] at h2

/-! ## Constancy of profiles for predecessor schemes (`BMRS^P`) -/

theorem profile_const_of_isPredBMRS {β F : Type*} {p : HeadlessBMRS β F}
    (hp : p.IsNormalForm) (hpred : p.IsPredBMRS)
    (u : List β) (hu : 0 < u.length) (r₁ r₂ : LocalVal F) :
    profile p u hu r₁ = profile p u hu r₂ := by
  have hstep : prefixStep p u r₁ = prefixStep p u r₂ := by
    ext V x f b
    simp only [prefixStep]
    exact Iff.of_eq (congrFun (congrFun
      (localStep_indep_vR_of_isPredBMRS hp hpred _ _ _ _ _ _ _) f) b)
  change (prefixStep p u r₁).lfp ⟨u.length - 1, by omega⟩ =
    (prefixStep p u r₂).lfp ⟨u.length - 1, by omega⟩
  rw [hstep]

end Papers.arxiv_2302_03074

end
