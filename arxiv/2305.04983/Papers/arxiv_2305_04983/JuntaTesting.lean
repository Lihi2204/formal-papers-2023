module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Srikanth Srinivasan,
   Madhu Sudan, "Low-Degree Testing Over Grids", arXiv:2305.04983,
   https://arxiv.org/abs/2305.04983. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2305_04983.JuntaInterpolationTest

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Distance Lemma and Junta-Degree Testing Theorem (`arXiv:2305.04983`, Sections 3.2–3.3)

This module formalizes Lemma 3.2 (`lemma_3_2_large_distance`) and the main symmetric Junta-Degree
Testing Theorem (Theorem 3.3, `theorem_3_3_junta_deg_test`) of Prashanth Amireddy, Srikanth
Srinivasan, and Madhu Sudan, *"Low-Degree Testing Over Grids"* (`arXiv:2305.04983`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Finset Function PaperLib PaperLib.Coding PaperLib.QueryComplexity
open scoped BigOperators

namespace Papers.arxiv_2305_04983

/-- Coordinatewise permutation preserves `juntaDegDist d` identically. -/
private lemma juntaDegDist_comp_perm {s r d : ℕ} [NeZero s] {G : Type*}
    [AddCommGroup G] [DecidableEq G]
    (α_perm : Fin r → Equiv.Perm (ZMod s)) (f : (Fin r → ZMod s) → G) :
    juntaDegDist d (fun y ↦ f (fun idx ↦ α_perm idx (y idx))) = juntaDegDist d f := by
  let Φ : (Fin r → ZMod s) ≃ (Fin r → ZMod s) :=
    { toFun := fun y idx ↦ α_perm idx (y idx)
      invFun := fun x idx ↦ (α_perm idx).symm (x idx)
      left_inv := fun y ↦ by ext idx; simp
      right_inv := fun x ↦ by ext idx; simp }
  have hham : ∀ g₁ g₂ : (Fin r → ZMod s) → G,
      hammingDist (g₁ ∘ Φ) (g₂ ∘ Φ) = hammingDist g₁ g₂ := by
    intro g₁ g₂
    unfold hammingDist
    exact Finset.card_bij (fun y _ ↦ Φ y)
      (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ _ _ h ↦ Φ.injective h)
      (fun x hx ↦ ⟨Φ.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hx).2⟩, Φ.apply_symm_apply x⟩)
  have hset : hammingDist (f ∘ Φ) '' juntaDegFamily (Fin r) (fun _ ↦ ZMod s) G d =
      hammingDist f '' juntaDegFamily (Fin r) (fun _ ↦ ZMod s) G d := by
    ext m
    simp only [Set.mem_image]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      let Q' := Q ∘ Φ.symm
      have hQ' : Q' ∈ juntaDegFamily (Fin r) (fun _ ↦ ZMod s) G d :=
        hQ.comp_subst (T := fun _ ↦ ZMod s) id (fun idx z ↦ (α_perm idx).symm z)
      refine ⟨Q', hQ', ?_⟩
      have hQ'Φ : Q' ∘ Φ = Q := by funext y; simp [Q']
      rw [← hham f Q', hQ'Φ]
    · rintro ⟨P, hP, rfl⟩
      let P' := P ∘ Φ
      have hP' : P' ∈ juntaDegFamily (Fin r) (fun _ ↦ ZMod s) G d :=
        hP.comp_subst (T := fun _ ↦ ZMod s) id (fun idx z ↦ α_perm idx z)
      exact ⟨P', hP', hham f P⟩
  exact relDistToSet_congr hset rfl

private lemma relDist_comp_fst_equiv {s r : ℕ} [NeZero s] {G : Type*} [DecidableEq G]
    (Split : (Fin (r + 1) → ZMod s) ≃ (Fin r → ZMod s) × ZMod s)
    (g Q : (Fin r → ZMod s) → G) :
    relDist (fun y ↦ g (Split y).1) (fun y ↦ Q (Split y).1) = relDist g Q := by
  classical
  rw [relDist_eq_div, relDist_eq_div]
  unfold hammingDist
  have hc : (Finset.univ.filter fun y : Fin (r + 1) → ZMod s ↦
      g (Split y).1 ≠ Q (Split y).1).card =
      (Finset.univ.filter fun z : Fin r → ZMod s ↦ g z ≠ Q z).card * s := by
    have h1 : (Finset.univ.filter fun y : Fin (r + 1) → ZMod s ↦
        g (Split y).1 ≠ Q (Split y).1).card =
        ((Finset.univ.filter fun z : Fin r → ZMod s ↦ g z ≠ Q z) ×ˢ
          (Finset.univ : Finset (ZMod s))).card := by
      refine Finset.card_bij (fun y _ ↦ Split y)
        (fun y hy ↦ Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩,
            Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Split.injective h)
        (fun p hp ↦ ⟨Split.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have h0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
          simpa [Split.apply_symm_apply p] using h0⟩, Split.apply_symm_apply p⟩)
    rw [h1, Finset.card_product, Finset.card_univ, ZMod.card]
  rw [hc, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, pow_succ]
  push_cast
  exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr (NeZero.ne s))

/-- **Lemma 3.2 (`lem:large`, Large-Distance Lemma, Section 3 L392 & Section 3.2 L683–886)**:
for `s ≥ 2`, `d : ℕ`, `k = nobleK juntaPsi s d`, and `t : ℕ` (`r = k + t + 1 > k`), if
`juntaEps1 juntaPsi s d < juntaDegDist d f`, then the fraction of step choices
`p : Fin (k + t + 1) × Fin (k + t) × Equiv.Perm (ZMod s)` for which
`juntaDegDist d (f ∘ stepEmbed p.1 p.2.1 p.2.2) ≤ juntaEps0 juntaPsi s d` is at most
`k ^ 2 / (2 * (k + t + 1) * (k + t))`. -/
theorem lemma_3_2_large_distance {s d t : ℕ} [NeZero s] (hs : 2 ≤ s)
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    (f : (Fin (nobleK juntaPsi s d + t + 1) → ZMod s) → G)
    (hlarge : juntaEps1 juntaPsi s d < juntaDegDist d f) :
    let k := nobleK juntaPsi s d
    let Step := Fin (k + t + 1) × Fin (k + t) × Equiv.Perm (ZMod s)
    (((Finset.univ.filter fun p : Step ↦
        juntaDegDist d (f ∘ stepEmbed p.1 p.2.1 p.2.2) ≤
          juntaEps0 juntaPsi s d).card : ℝ) /
      (Fintype.card Step : ℝ)) ≤
      ((k : ℝ) ^ 2) / (2 * ((k + t + 1 : ℕ) : ℝ) * ((k + t : ℕ) : ℝ)) := by
  classical
  dsimp only
  obtain ⟨hdiv4, hL_ge1, hd_lt_L, _, _, h2sε0, hcomb⟩ :=
    juntaPsi_param_bounds (s := s) (d := d) hs
  let k := nobleK juntaPsi s d
  let L := k / 4
  let r := k + t
  let Step := Fin (r + 1) × Fin r × Equiv.Perm (ZMod s)
  let ε₀ := juntaEps0 juntaPsi s d
  let ε₁ := juntaEps1 juntaPsi s d
  by_contra hgt
  push Not at hgt
  have hStep_card : Fintype.card Step = (r + 1) * r * Fintype.card (Equiv.Perm (ZMod s)) := by
    dsimp [Step]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc]
  have hr_pos : 1 ≤ r := by
    have : 4 ≤ k := by have := Nat.mul_div_cancel' hdiv4; omega
    omega
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
  have hr1_pos_r : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r + 1)
  have hStep_pos : (0 : ℝ) < (Fintype.card Step : ℝ) := by
    have : Nonempty Step := ⟨(0, ⟨0, hr_pos⟩, Equiv.refl _)⟩
    exact_mod_cast Fintype.card_pos
  let BadSteps := Finset.univ.filter fun p : Step ↦
    juntaDegDist d (f ∘ stepEmbed p.1 p.2.1 p.2.2) ≤ ε₀
  have hBad_gt : 8 * L ^ 2 * Fintype.card (Equiv.Perm (ZMod s)) < BadSteps.card := by
    have hk_4L : k = 4 * L := (Nat.mul_div_cancel' hdiv4).symm
    have hmul := (div_lt_div_iff₀
      (by positivity : (0 : ℝ) < 2 * ((r + 1 : ℕ) : ℝ) * (r : ℝ)) hStep_pos).mp hgt
    rw [hStep_card] at hmul
    have hreal : (8 * (L : ℝ) ^ 2 * (Fintype.card (Equiv.Perm (ZMod s)) : ℝ)) *
        (2 * ((r + 1 : ℕ) : ℝ) * (r : ℝ)) <
        (BadSteps.card : ℝ) * (2 * ((r + 1 : ℕ) : ℝ) * (r : ℝ)) := by
      have hk_r : (k : ℝ) ^ 2 = 16 * (L : ℝ) ^ 2 := by rw [hk_4L]; push_cast; ring
      change ((k : ℝ) ^ 2) *
        (((r + 1 : ℕ) * r * Fintype.card (Equiv.Perm (ZMod s)) : ℕ) : ℝ) <
        (BadSteps.card : ℝ) * (2 * ((r + 1 : ℕ) : ℝ) * (r : ℝ)) at hmul
      push_cast at hmul ⊢
      rw [hk_r] at hmul
      linarith [show (8 * (L : ℝ) ^ 2 * (Fintype.card (Equiv.Perm (ZMod s)) : ℝ)) *
          (2 * ((r : ℝ) + 1) * (r : ℝ)) =
        (16 * (L : ℝ) ^ 2) * (((r : ℝ) + 1) * (r : ℝ) *
          (Fintype.card (Equiv.Perm (ZMod s)) : ℝ)) by ring]
    have hlt_r := lt_of_mul_lt_mul_right hreal (by positivity)
    exact_mod_cast hlt_r
  have hex_π : ∃ π : Equiv.Perm (ZMod s),
      8 * L ^ 2 <
        (Finset.univ.filter fun ji : Fin (r + 1) × Fin r ↦
          juntaDegDist d (f ∘ stepEmbed ji.1 ji.2 π) ≤ ε₀).card := by
    by_contra hall
    push Not at hall
    have hsum : BadSteps.card =
        ∑ π : Equiv.Perm (ZMod s),
          (Finset.univ.filter fun ji : Fin (r + 1) × Fin r ↦
            juntaDegDist d (f ∘ stepEmbed ji.1 ji.2 π) ≤ ε₀).card := by
      have hbi : BadSteps = (Finset.univ : Finset (Equiv.Perm (ZMod s))).biUnion
          (fun π ↦ (Finset.univ.filter fun ji : Fin (r + 1) × Fin r ↦
            juntaDegDist d (f ∘ stepEmbed ji.1 ji.2 π) ≤ ε₀).image
              (fun ji ↦ (ji.1, ji.2, π))) := by
        ext ⟨j, i', π⟩
        simp only [BadSteps, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image]
        exact ⟨fun h ↦ ⟨π, ⟨(j, i'), h, rfl⟩⟩,
          fun ⟨_, ⟨_, h, hEq⟩⟩ ↦ by cases hEq; exact h⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun π _ ↦
          Finset.card_image_of_injective _ (fun a b h ↦ by
            rcases Prod.mk.inj h with ⟨h1, h2⟩
            exact Prod.ext h1 (Prod.mk.inj h2).1)
      · intro π₁ _ π₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, h1⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, h2⟩
        exact hne ((congrArg (fun q : Step ↦ q.2.2) h1).trans
          (congrArg (fun q : Step ↦ q.2.2) h2).symm)
    have hle : BadSteps.card ≤ Fintype.card (Equiv.Perm (ZMod s)) * (8 * L ^ 2) := by
      rw [hsum]
      calc ∑ π : Equiv.Perm (ZMod s), _
        _ ≤ ∑ _π : Equiv.Perm (ZMod s), (8 * L ^ 2) := Finset.sum_le_sum fun π _ ↦ hall π
        _ = Fintype.card (Equiv.Perm (ZMod s)) * (8 * L ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    linarith
  obtain ⟨π, hπ_gt⟩ := hex_π
  let edgeOf (ji : Fin (r + 1) × Fin r) : Fin (r + 1) × Fin (r + 1) :=
    (ji.1.succAbove ji.2, ji.1)
  have hedgeOf_inj : Function.Injective edgeOf := by
    intro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ hEq
    rcases Prod.mk.inj hEq with ⟨hi, hj⟩
    subst hj
    exact Prod.ext rfl (Fin.succAbove_right_injective hi)
  let BadJI := Finset.univ.filter fun ji : Fin (r + 1) × Fin r ↦
    juntaDegDist d (f ∘ stepEmbed ji.1 ji.2 π) ≤ ε₀
  let E_digraph := BadJI.image edgeOf
  have hE_loop : ∀ e ∈ E_digraph, e.1 ≠ e.2 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨⟨j, i'⟩, _, rfl⟩
    exact Fin.succAbove_ne j i'
  have hE_card : 8 * L ^ 2 < E_digraph.card := by
    rw [Finset.card_image_of_injective _ hedgeOf_inj]
    exact hπ_gt
  have hbad_edge : ∀ i j : Fin (r + 1), (i, j) ∈ E_digraph →
      ∃ (i' : Fin r) (Q : (Fin r → ZMod s) → G),
        j.succAbove i' = i ∧
        IsJuntaDegreeLE d Q ∧
        relDist (f ∘ stepEmbed j i' π) Q ≤ ε₀ := by
    intro i j hij
    rcases Finset.mem_image.mp hij with ⟨⟨j₀, i'⟩, hmem, hEq⟩
    rcases Prod.mk.inj hEq with ⟨hi_eq, hj_eq⟩
    subst hj_eq
    have hdist_le := (Finset.mem_filter.mp hmem).2
    obtain ⟨Q, hQ_deg, hQ_dist⟩ := exists_mem_relDistToSet_eq
      (f ∘ stepEmbed j₀ i' π) (juntaDegFamily_nonempty (Fin r) (fun _ ↦ ZMod s) G d)
    exact ⟨i', Q, hi_eq, hQ_deg, hQ_dist.trans_le hdist_le⟩
  suffices hunified :
      ∃ (L_set : Finset (Fin (r + 1))) (τ : Fin (r + 1) → Fin (r + 1))
        (α_perm : Fin (r + 1) → Equiv.Perm (ZMod s))
        (P_h : Fin (r + 1) → (Fin (r + 1) → ZMod s) → G),
        L_set.card = L ∧
        (∀ h ∈ L_set, τ h ∉ L_set) ∧
        (∀ h ∈ L_set, IsJuntaDegreeLE d (P_h h)) ∧
        (∀ h ∈ L_set, DependsOn (P_h h) ({h}ᶜ : Set (Fin (r + 1)))) ∧
        (∀ h ∈ L_set,
          relDist (fun y ↦ f (fun idx ↦ α_perm idx ((Function.update y h (y (τ h))) idx)))
            (P_h h) ≤ ε₀) by
    rcases hunified with ⟨L_set, τ, α_perm, P_h, hL_card, hτ, hdeg, hindep, hclose⟩
    let f_tilde : (Fin (r + 1) → ZMod s) → G := fun y ↦ f (fun idx ↦ α_perm idx (y idx))
    obtain ⟨P_tilde, hP_deg, _, hP_dist⟩ :=
      claim_3_8_low_deg_interpolation hs hτ (hL_card ▸ hd_lt_L) h2sε0
        f_tilde P_h hdeg hindep hclose
    rw [hL_card] at hP_dist
    have hdist_tilde : juntaDegDist d f_tilde ≤ ε₁ :=
      (relDistToSet_le_of_mem f_tilde hP_deg).trans (hP_dist.trans hcomb)
    rw [juntaDegDist_comp_perm α_perm f] at hdist_tilde
    linarith
  rcases exists_matching_or_star_of_card_gt hL_ge1 hE_loop hE_card with
    ⟨u, v, _, hv_inj, huv_disj, hEdges⟩ |
    ⟨center, leaf, hleaf_inj, hEdges⟩ |
    ⟨center, leaf, hleaf_inj, hEdges⟩
  · -- Case A: Matching `(u a, v a) ∈ E_digraph` (`L_set = image v`, `τ (v a) = u a`).
    let L_set : Finset (Fin (r + 1)) := Finset.univ.image v
    have hL_card : L_set.card = L := by
      rw [Finset.card_image_of_injective _ hv_inj, Finset.card_fin]
    let τ : Fin (r + 1) → Fin (r + 1) := fun j ↦
      if hj : ∃ a : Fin L, v a = j then u hj.choose else 0
    have hτ_val : ∀ a : Fin L, τ (v a) = u a := by
      intro a
      have hex : ∃ b : Fin L, v b = v a := ⟨a, rfl⟩
      simp only [τ, hex, ↓reduceDIte]
      rw [hv_inj hex.choose_spec]
    have hτ_out : ∀ h ∈ L_set, τ h ∉ L_set := by
      intro h hh hmem
      rcases Finset.mem_image.mp hh with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨b, _, hb⟩
      rw [hτ_val a] at hb
      exact huv_disj a b hb.symm
    let α_perm : Fin (r + 1) → Equiv.Perm (ZMod s) :=
      fun idx ↦ if idx ∈ L_set then π else Equiv.refl _
    have hex_Ph : ∀ a : Fin L, ∃ Q_ext : (Fin (r + 1) → ZMod s) → G,
        IsJuntaDegreeLE d Q_ext ∧
        DependsOn Q_ext ({v a}ᶜ : Set (Fin (r + 1))) ∧
        relDist (fun y ↦ f (fun idx ↦ α_perm idx ((Function.update y (v a) (y (u a))) idx)))
          Q_ext ≤ ε₀ := by
      intro a
      obtain ⟨i', Q, hi', hQ_deg, hQ_dist⟩ := hbad_edge (u a) (v a) (hEdges a)
      let drop_a (y : Fin (r + 1) → ZMod s) : Fin r → ZMod s :=
        fun m ↦ α_perm ((v a).succAbove m) (y ((v a).succAbove m))
      let Q_ext : (Fin (r + 1) → ZMod s) → G := fun y ↦ Q (drop_a y)
      refine ⟨Q_ext, hQ_deg.comp_subst (T := fun _ ↦ ZMod s) (fun m ↦ (v a).succAbove m)
        (fun m z ↦ α_perm ((v a).succAbove m) z),
        fun y₁ y₂ hy ↦ ?_, ?_⟩
      · dsimp [Q_ext, drop_a]
        congr 1; ext m
        have hne : (v a).succAbove m ≠ v a := Fin.succAbove_ne (v a) m
        rw [hy _ (Set.mem_compl_singleton_iff.mpr hne)]
      · have hf_eq : ∀ y : Fin (r + 1) → ZMod s,
            f (fun idx ↦ α_perm idx ((Function.update y (v a) (y (u a))) idx)) =
              (f ∘ stepEmbed (v a) i' π) (drop_a y) := by
          intro y
          dsimp [Function.comp_apply]
          congr 1; ext idx
          refine Fin.succAboveCases (v a) ?_ (fun m ↦ ?_) idx
          · have hv_mem : v a ∈ L_set := Finset.mem_image_of_mem v (Finset.mem_univ a)
            have hu_not : u a ∉ L_set := by
              have := hτ_out (v a) hv_mem
              rwa [hτ_val a] at this
            simp [drop_a, hi', α_perm, hv_mem, hu_not]
          · simp [drop_a]
        let Split_a : (Fin (r + 1) → ZMod s) ≃ (Fin r → ZMod s) × ZMod s :=
          { toFun := fun y ↦ (drop_a y, y (v a))
            invFun := fun ⟨z, b⟩ ↦
              Fin.insertNth (v a) b (fun m ↦ (α_perm ((v a).succAbove m)).symm (z m))
            left_inv := fun y ↦ by
              ext idx
              refine Fin.succAboveCases (v a) (by simp) (fun m ↦ by simp [drop_a]) idx
            right_inv := fun ⟨z, b⟩ ↦ by
              ext1
              · ext m; simp [drop_a]
              · simp }
        simp_rw [hf_eq]
        exact (relDist_comp_fst_equiv Split_a (f ∘ stepEmbed (v a) i' π) Q).trans_le hQ_dist
    choose Q_a hQ_a using hex_Ph
    let P_h : Fin (r + 1) → (Fin (r + 1) → ZMod s) → G := fun h ↦
      if hh : ∃ a : Fin L, v a = h then Q_a hh.choose else 0
    refine ⟨L_set, τ, α_perm, P_h, hL_card, hτ_out, fun h hh ↦ ?_, fun h hh ↦ ?_, fun h hh ↦ ?_⟩
    · rcases Finset.mem_image.mp hh with ⟨a, _, rfl⟩
      have hex : ∃ b : Fin L, v b = v a := ⟨a, rfl⟩
      simp only [P_h, hex, ↓reduceDIte]
      exact (hQ_a hex.choose).1
    · rcases Finset.mem_image.mp hh with ⟨a, _, rfl⟩
      have hex : ∃ b : Fin L, v b = v a := ⟨a, rfl⟩
      have hab : hex.choose = a := hv_inj hex.choose_spec
      simp only [P_h, hex, ↓reduceDIte, hab]
      exact (hQ_a a).2.1
    · rcases Finset.mem_image.mp hh with ⟨a, _, rfl⟩
      have hex : ∃ b : Fin L, v b = v a := ⟨a, rfl⟩
      have hab : hex.choose = a := hv_inj hex.choose_spec
      simp only [P_h, hex, ↓reduceDIte, hab, hτ_val a]
      exact (hQ_a a).2.2
  · -- Case B: Out-Star `(center, leaf a) ∈ E_digraph` (`L_set = image leaf`, `τ _ = center`).
    let L_set : Finset (Fin (r + 1)) := Finset.univ.image leaf
    have hL_card : L_set.card = L := by
      rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_fin]
    have hcenter_out : center ∉ L_set := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
      exact (hEdges a).1 ha
    let τ : Fin (r + 1) → Fin (r + 1) := fun _ ↦ center
    let α_perm : Fin (r + 1) → Equiv.Perm (ZMod s) :=
      fun idx ↦ if idx ∈ L_set then π else Equiv.refl _
    have hex_Ph : ∀ a : Fin L, ∃ Q_ext : (Fin (r + 1) → ZMod s) → G,
        IsJuntaDegreeLE d Q_ext ∧
        DependsOn Q_ext ({leaf a}ᶜ : Set (Fin (r + 1))) ∧
        relDist (fun y ↦ f (fun idx ↦ α_perm idx ((Function.update y (leaf a) (y center)) idx)))
          Q_ext ≤ ε₀ := by
      intro a
      obtain ⟨i', Q, hi', hQ_deg, hQ_dist⟩ := hbad_edge center (leaf a) (hEdges a).2
      let drop_a (y : Fin (r + 1) → ZMod s) : Fin r → ZMod s :=
        fun m ↦ α_perm ((leaf a).succAbove m) (y ((leaf a).succAbove m))
      let Q_ext : (Fin (r + 1) → ZMod s) → G := fun y ↦ Q (drop_a y)
      refine ⟨Q_ext, hQ_deg.comp_subst (T := fun _ ↦ ZMod s) (fun m ↦ (leaf a).succAbove m)
        (fun m z ↦ α_perm ((leaf a).succAbove m) z),
        fun y₁ y₂ hy ↦ ?_, ?_⟩
      · dsimp [Q_ext, drop_a]
        congr 1; ext m
        exact congrArg _ (hy _ (Set.mem_compl_singleton_iff.mpr (Fin.succAbove_ne (leaf a) m)))
      · have hf_eq : ∀ y : Fin (r + 1) → ZMod s,
            f (fun idx ↦ α_perm idx ((Function.update y (leaf a) (y center)) idx)) =
              (f ∘ stepEmbed (leaf a) i' π) (drop_a y) := by
          intro y
          dsimp [Function.comp_apply]
          congr 1; ext idx
          refine Fin.succAboveCases (leaf a) ?_ (fun m ↦ ?_) idx
          · have hmem : leaf a ∈ L_set := Finset.mem_image_of_mem leaf (Finset.mem_univ a)
            simp [drop_a, hi', α_perm, hmem, hcenter_out]
          · simp [drop_a]
        let Split_a : (Fin (r + 1) → ZMod s) ≃ (Fin r → ZMod s) × ZMod s :=
          { toFun := fun y ↦ (drop_a y, y (leaf a))
            invFun := fun p ↦
              Fin.insertNth (leaf a) p.2 (fun m ↦ (α_perm ((leaf a).succAbove m)).symm (p.1 m))
            left_inv := fun y ↦ by
              ext idx
              refine Fin.succAboveCases (leaf a) (by simp) (fun m ↦ by simp [drop_a]) idx
            right_inv := fun ⟨z, b⟩ ↦ by
              ext1
              · ext m; simp [drop_a]
              · simp }
        simp_rw [hf_eq]
        exact (relDist_comp_fst_equiv Split_a (f ∘ stepEmbed (leaf a) i' π) Q).trans_le hQ_dist
    choose Q_a hQ_a using hex_Ph
    let P_h : Fin (r + 1) → (Fin (r + 1) → ZMod s) → G := fun h ↦
      if hh : ∃ a : Fin L, leaf a = h then Q_a hh.choose else 0
    refine ⟨L_set, τ, α_perm, P_h, hL_card, fun _ _ ↦ hcenter_out, fun h hh ↦ ?_,
      fun h hh ↦ ?_, fun h hh ↦ ?_⟩
    · rcases Finset.mem_image.mp hh with ⟨a, _, rfl⟩
      have hex : ∃ b : Fin L, leaf b = leaf a := ⟨a, rfl⟩
      simp only [P_h, hex, ↓reduceDIte]
      exact (hQ_a hex.choose).1
    · rcases Finset.mem_image.mp hh with ⟨a, _, rfl⟩
      have hex : ∃ b : Fin L, leaf b = leaf a := ⟨a, rfl⟩
      have hab : hex.choose = a := hleaf_inj hex.choose_spec
      simp only [P_h, hex, ↓reduceDIte, hab]
      exact (hQ_a a).2.1
    · rcases Finset.mem_image.mp hh with ⟨a, _, rfl⟩
      have hex : ∃ b : Fin L, leaf b = leaf a := ⟨a, rfl⟩
      have hab : hex.choose = a := hleaf_inj hex.choose_spec
      simp only [P_h, hex, ↓reduceDIte, hab]
      exact (hQ_a a).2.2
  · -- Case C: In-Star `(leaf a, center) ∈ E_digraph` (`L_set = image leaf`, `τ _ = center`).
    let L_set : Finset (Fin (r + 1)) := Finset.univ.image leaf
    have hL_card : L_set.card = L := by
      rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_fin]
    have hcenter_out : center ∉ L_set := by
      intro hm
      rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
      exact (hEdges a).1 ha
    let τ : Fin (r + 1) → Fin (r + 1) := fun _ ↦ center
    let α_perm : Fin (r + 1) → Equiv.Perm (ZMod s) :=
      fun idx ↦ if idx = center then π else Equiv.refl _
    have hex_Ph : ∀ a : Fin L, ∃ Q_ext : (Fin (r + 1) → ZMod s) → G,
        IsJuntaDegreeLE d Q_ext ∧
        DependsOn Q_ext ({leaf a}ᶜ : Set (Fin (r + 1))) ∧
        relDist (fun y ↦ f (fun idx ↦ α_perm idx ((Function.update y (leaf a) (y center)) idx)))
          Q_ext ≤ ε₀ := by
      intro a
      obtain ⟨i', Q, hi', hQ_deg, hQ_dist⟩ := hbad_edge (leaf a) center (hEdges a).2
      let proj_a (y : Fin (r + 1) → ZMod s) : Fin r → ZMod s :=
        fun m ↦ if m = i' then y center else y (center.succAbove m)
      let Q_ext : (Fin (r + 1) → ZMod s) → G := fun y ↦ Q (proj_a y)
      have hQ_ext_deg : IsJuntaDegreeLE d Q_ext := by
        have hEq : Q_ext =
            fun y ↦ Q (fun m ↦ y (if m = i' then center else center.succAbove m)) := by
          funext y; dsimp [Q_ext]; congr 1; funext m; by_cases hm : m = i' <;> simp [proj_a, hm]
        rw [hEq]
        exact hQ_deg.comp_subst (T := fun _ ↦ ZMod s)
          (fun m ↦ if m = i' then center else center.succAbove m) (fun _ ↦ id)
      refine ⟨Q_ext, hQ_ext_deg, fun y₁ y₂ hy ↦ ?_, ?_⟩
      · dsimp [Q_ext, proj_a]
        congr 1; ext m
        by_cases hm : m = i'
        · subst hm
          simp only [↓reduceIte]
          exact hy center (Set.mem_compl_singleton_iff.mpr (hEdges a).1.symm)
        · simp only [hm, ↓reduceIte]
          have hne : center.succAbove m ≠ leaf a := fun hEq ↦
            hm (Fin.succAbove_right_injective (hEq.trans hi'.symm))
          exact hy _ (Set.mem_compl_singleton_iff.mpr hne)
      · have hf_eq : ∀ y : Fin (r + 1) → ZMod s,
            f (fun idx ↦ α_perm idx ((Function.update y (leaf a) (y center)) idx)) =
              (f ∘ stepEmbed center i' π) (proj_a y) := by
          intro y
          dsimp [Function.comp_apply]
          congr 1; ext idx
          refine Fin.succAboveCases center ?_ (fun m ↦ ?_) idx
          · simp [proj_a, α_perm, Function.update_of_ne (hEdges a).1.symm]
          · by_cases hm : m = i'
            · subst hm
              rw [stepEmbed_succAbove]
              simp [proj_a, hi', α_perm, (hEdges a).1]
            · have hne_leaf : center.succAbove m ≠ leaf a := fun hEq ↦
                hm (Fin.succAbove_right_injective (hEq.trans hi'.symm))
              have hne_center : center.succAbove m ≠ center := Fin.succAbove_ne center m
              simp [proj_a, hm, α_perm, hne_center, Function.update_of_ne hne_leaf]
        let Split_a : (Fin (r + 1) → ZMod s) ≃ (Fin r → ZMod s) × ZMod s :=
          { toFun := fun y ↦ (proj_a y, y (leaf a))
            invFun := fun p ↦
              Function.update (Fin.insertNth center (p.1 i') p.1) (leaf a) p.2
            left_inv := fun y ↦ by
              ext idx
              dsimp only
              refine Fin.succAboveCases center ?_ (fun m ↦ ?_) idx
              · rw [Function.update_of_ne (hEdges a).1.symm]
                simp [proj_a]
              · by_cases hm : m = i'
                · subst hm; rw [hi']; simp
                · have hne_leaf : center.succAbove m ≠ leaf a := fun hEq ↦
                    hm (Fin.succAbove_right_injective (hEq.trans hi'.symm))
                  rw [Function.update_of_ne hne_leaf]
                  simp [proj_a, hm]
            right_inv := fun ⟨z, b⟩ ↦ by
              ext1
              · ext m
                dsimp [proj_a]
                by_cases hm : m = i'
                · subst hm
                  simp only [↓reduceIte]
                  rw [Function.update_of_ne (hEdges a).1.symm, Fin.insertNth_apply_same]
                · simp only [hm, ↓reduceIte]
                  have hne_leaf : center.succAbove m ≠ leaf a := fun hEq ↦
                    hm (Fin.succAbove_right_injective (hEq.trans hi'.symm))
                  rw [Function.update_of_ne hne_leaf, Fin.insertNth_apply_succAbove]
              · simp }
        simp_rw [hf_eq]
        exact (relDist_comp_fst_equiv Split_a (f ∘ stepEmbed center i' π) Q).trans_le hQ_dist
    choose Q_a hQ_a using hex_Ph
    let P_h : Fin (r + 1) → (Fin (r + 1) → ZMod s) → G := fun h ↦
      if hh : ∃ a : Fin L, leaf a = h then Q_a hh.choose else 0
    refine ⟨L_set, τ, α_perm, P_h, hL_card, fun _ _ ↦ hcenter_out, fun h hh ↦ ?_,
      fun h hh ↦ ?_, fun h hh ↦ ?_⟩
    · rcases Finset.mem_image.mp hh with ⟨a, _, rfl⟩
      have hex : ∃ b : Fin L, leaf b = leaf a := ⟨a, rfl⟩
      simp only [P_h, hex, ↓reduceDIte]
      exact (hQ_a hex.choose).1
    · rcases Finset.mem_image.mp hh with ⟨a, _, rfl⟩
      have hex : ∃ b : Fin L, leaf b = leaf a := ⟨a, rfl⟩
      have hab : hex.choose = a := hleaf_inj hex.choose_spec
      simp only [P_h, hex, ↓reduceDIte, hab]
      exact (hQ_a a).2.1
    · rcases Finset.mem_image.mp hh with ⟨a, _, rfl⟩
      have hex : ∃ b : Fin L, leaf b = leaf a := ⟨a, rfl⟩
      have hab : hex.choose = a := hleaf_inj hex.choose_spec
      simp only [P_h, hex, ↓reduceDIte, hab]
      exact (hQ_a a).2.2

/-! ### Theorem 3.3: Soundness and Completeness of `juntaDegTester` -/

/-- Overall single-invocation soundness rate `ε_junta(s, d)` of `juntaDegTester` (`main.tex` L401,
L432: `ε_small * ε₀ * 4 ^ (-k / 2) = s ^ (-O(s^2 d))`). -/
def juntaTestRate (s d : ℕ) : ℝ :=
  juntaEpsSmall juntaPsi s d * juntaEps0 juntaPsi s d *
    ((1 / 4 : ℝ)) ^ (nobleK juntaPsi s d)

/-- `juntaTestRate s d` is strictly positive for all `s ≥ 2` and `d : ℕ`. -/
theorem juntaTestRate_pos {s d : ℕ} (hs : 2 ≤ s) : 0 < juntaTestRate s d := by
  unfold juntaTestRate
  obtain ⟨_, _, h1, _⟩ := juntaEps1_bounds (ψ := juntaPsi) (d := d) hs
  obtain ⟨_, _, _, h2, _, _, _⟩ := juntaPsi_param_bounds (s := s) (d := d) hs
  positivity

private lemma one_sub_ge_quarter_rpow {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    ((1 / 4 : ℝ)) ^ x ≤ 1 - x := by
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ ((1 / 4 : ℝ)) ^ t) := by
    have hrw : (fun t : ℝ ↦ ((1 / 4 : ℝ)) ^ t) =
        fun t : ℝ ↦ Real.exp (Real.log (1 / 4 : ℝ) * t) := by
      ext t
      rw [Real.rpow_def_of_pos (by norm_num)]
    rw [hrw]
    exact convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (Real.log (1 / 4 : ℝ)))
  have hpt := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 2 : ℝ))
    (show 0 ≤ 1 - 2 * x by linarith) (show 0 ≤ 2 * x by linarith) (by ring)
  have hcomb : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (1 / 2 : ℝ) = x := by
    simp only [smul_eq_mul]; ring
  have hhalf : ((1 / 4 : ℝ)) ^ (1 / 2 : ℝ) = 1 / 2 := by
    have h4 : (1 / 4 : ℝ) = ((1 / 2 : ℝ)) ^ (2 : ℝ) := by norm_num
    rw [h4, ← Real.rpow_mul (by norm_num)]
    norm_num
  dsimp only at hpt
  rw [hcomb, Real.rpow_zero, hhalf] at hpt
  simp only [smul_eq_mul] at hpt
  linarith

/-- **Theorem 3.3 (Main symmetric Junta-Degree Testing Theorem, Section 3 L400–433)**:
for `s ≥ 2`, `d n : ℕ`, and `k = nobleK juntaPsi s d = O(s^2 d)`, `juntaDegTester s d k n` makes
`s ^ min n k ≤ s ^ k = s ^ O(s^2 d)` non-adaptive queries to `f : (Fin n → ZMod s) → G`, accepts
every junta-degree-`d` function with probability `1`, and rejects every `f` with probability at
least `juntaTestRate s d * juntaDegDist d f`. -/
theorem theorem_3_3_junta_deg_test {s d n : ℕ} [NeZero s] (hs : 2 ≤ s)
    {G : Type*} [AddCommGroup G] [DecidableEq G] :
    let k := nobleK juntaPsi s d
    have hk : 1 ≤ k := by
      have := (nobleW_bounds (ψ := juntaPsi) (d := d) (by decide) hs).1; omega
    ∀ f : (Fin n → ZMod s) → G,
      (IsJuntaDegreeLE d f → (juntaDegTester s d k n hk G).acceptProb f = 1) ∧
      juntaTestRate s d * juntaDegDist d f ≤ (juntaDegTester s d k n hk G).rejectProb f := by
  classical
  dsimp only
  let ψ := juntaPsi
  have hψ256 : 256 ≤ ψ := by decide
  let k := nobleK ψ s d
  obtain ⟨hk1024, _, _, _, _⟩ := nobleW_bounds (d := d) hψ256 hs
  have hk : 1 ≤ k := by omega
  obtain ⟨_, _, _, hε0_pos, hε0_le_ε1, _, _⟩ := juntaPsi_param_bounds (s := s) (d := d) hs
  obtain ⟨hε1_pos, hε1_le1, hεs_pos, hεs_le1⟩ := juntaEps1_bounds (ψ := ψ) (d := d) hs
  have hrate_le_small : juntaTestRate s d ≤ juntaEpsSmall ψ s d := by
    unfold juntaTestRate
    have hpow1 : ((1 / 4 : ℝ)) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hε0_le1 : juntaEps0 ψ s d ≤ 1 := hε0_le_ε1.trans hε1_le1
    calc juntaEpsSmall ψ s d * juntaEps0 ψ s d * ((1 / 4 : ℝ)) ^ k
      _ ≤ juntaEpsSmall ψ s d * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hε0_le1 hεs_pos.le) hpow1
            (by positivity) (by positivity)
      _ = juntaEpsSmall ψ s d := by ring
  intro f
  by_cases hle : n ≤ k
  · have hacc : (juntaDegTester s d k n hk G).acceptProb f =
        if IsJuntaDegreeLE d f then 1 else 0 :=
      acceptProb_juntaDegTester_of_le hk hle f
    have hrej : (juntaDegTester s d k n hk G).rejectProb f =
        if IsJuntaDegreeLE d f then 0 else 1 := by
      rw [NonAdaptiveTester.rejectProb_eq_one_sub_acceptProb, hacc]
      split_ifs <;> ring
    refine ⟨fun hf ↦ by rw [hacc]; simp only [eq_true hf, ↓reduceIte], ?_⟩
    by_cases hf : IsJuntaDegreeLE d f
    · have h0 : juntaDegDist d f = 0 :=
        (relDistToSet_eq_zero_iff f (juntaDegFamily_nonempty _ _ G d)).mpr hf
      rw [h0, mul_zero, hrej]
      simp only [eq_true hf, ↓reduceIte, le_refl]
    · rw [hrej]
      simp only [eq_false hf, ↓reduceIte]
      have hδ_le1 : juntaDegDist d f ≤ 1 :=
        relDistToSet_le_one f (juntaDegFamily_nonempty _ _ G d)
      have hrate_le1 : juntaTestRate s d ≤ 1 := hrate_le_small.trans hεs_le1
      calc juntaTestRate s d * juntaDegDist d f
        _ ≤ 1 * 1 := mul_le_mul hrate_le1 hδ_le1
            (relDistToSet_nonneg _ _) (by norm_num)
        _ = 1 := one_mul 1
  · obtain ⟨t₀, ht₀_pos, hkt₀⟩ : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ n = k + t₀ :=
      ⟨n - k, by omega, by omega⟩
    let θ (t : ℕ) : ℝ :=
      ∏ m ∈ Finset.range t,
        (1 - ((k : ℝ) ^ 2) / (2 * ((k + m + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ)))
    have hθ_bounds : ∀ t : ℕ, ((1 / 4 : ℝ)) ^ k ≤ θ t ∧ θ t ≤ 1 := by
      intro t
      have hterm_bds : ∀ m : ℕ,
          0 ≤ ((k : ℝ) ^ 2) / (2 * ((k + m + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ)) ∧
          ((k : ℝ) ^ 2) / (2 * ((k + m + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ)) ≤ 1 / 2 := by
        intro m
        have hkm_pos : (0 : ℝ) < ((k + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + m)
        have hkm1_pos : (0 : ℝ) < ((k + m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < k + m + 1)
        refine ⟨by positivity, ?_⟩
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hk_le_km : (k : ℝ) ≤ ((k + m : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right k m)
        have hk_le_km1 : (k : ℝ) ≤ ((k + m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.le_add_right k (m + 1))
        nlinarith
      refine ⟨?_, Finset.prod_le_one₀ (fun m _ ↦ by linarith [(hterm_bds m).2])
        (fun m _ ↦ by linarith [(hterm_bds m).1])⟩
      calc ((1 / 4 : ℝ)) ^ k
        _ = ((1 / 4 : ℝ)) ^ (k : ℝ) := (Real.rpow_natCast _ k).symm
        _ ≤ ((1 / 4 : ℝ)) ^
              (∑ m ∈ Finset.range t,
                ((k : ℝ) ^ 2) / (2 * ((k + m + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ))) := by
            refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
            have htele : ∀ u : ℕ,
                ∑ m ∈ Finset.range u,
                  (1 : ℝ) / (((k + m + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ)) =
                  1 / (k : ℝ) - 1 / ((k + u : ℕ) : ℝ) := by
              intro u
              induction u with
              | zero => simp
              | succ u ih =>
                  rw [Finset.sum_range_succ, ih]
                  have h1 : (0 : ℝ) < ((k + u : ℕ) : ℝ) := by
                    exact_mod_cast (by omega : 0 < k + u)
                  have h2 : (0 : ℝ) < ((k + (u + 1) : ℕ) : ℝ) := by
                    exact_mod_cast (by omega : 0 < k + (u + 1))
                  have hcast : ((k + (u + 1) : ℕ) : ℝ) = ((k + u : ℕ) : ℝ) + 1 := by
                    push_cast; ring
                  have hcast2 : ((k + u + 1 : ℕ) : ℝ) = ((k + u : ℕ) : ℝ) + 1 := by
                    push_cast; ring
                  rw [hcast, hcast2]
                  field_simp
                  ring
            have hrew : (∑ m ∈ Finset.range t,
                ((k : ℝ) ^ 2) / (2 * ((k + m + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ))) =
                (((k : ℝ) ^ 2) / 2) *
                  ∑ m ∈ Finset.range t,
                    (1 : ℝ) / (((k + m + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ ↦ by ring
            rw [hrew, htele t]
            have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
            have hkt_pos_r : (0 : ℝ) < ((k + t : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 0 < k + t)
            have hsub_le : 1 / (k : ℝ) - 1 / ((k + t : ℕ) : ℝ) ≤ 1 / (k : ℝ) :=
              sub_le_self _ (by positivity)
            calc (((k : ℝ) ^ 2) / 2) * (1 / (k : ℝ) - 1 / ((k + t : ℕ) : ℝ))
              _ ≤ (((k : ℝ) ^ 2) / 2) * (1 / (k : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsub_le (by positivity)
              _ = (k : ℝ) / 2 := by field_simp
              _ ≤ (k : ℝ) := by linarith
        _ = ∏ m ∈ Finset.range t,
              ((1 / 4 : ℝ)) ^
                (((k : ℝ) ^ 2) / (2 * ((k + m + 1 : ℕ) : ℝ) * ((k + m : ℕ) : ℝ))) := by
            induction t with
            | zero => simp
            | succ u ih =>
                rw [Finset.sum_range_succ, Real.rpow_add (by norm_num), Finset.prod_range_succ, ih]
        _ ≤ θ t := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
            (fun m _ ↦ one_sub_ge_quarter_rpow (hterm_bds m).1 (hterm_bds m).2)
    have hlarge_ind : ∀ (t : ℕ) (g : (Fin (k + t) → ZMod s) → G),
        juntaEps1 ψ s d < juntaDegDist d g →
        θ t * (juntaEpsSmall ψ s d * juntaEps0 ψ s d) ≤
          (juntaDegTesterAux s d k hk G t).rejectProb g := by
      intro t
      induction t with
      | zero =>
          intro g hgt0
          have hnot_deg : ¬ IsJuntaDegreeLE d g := by
            intro hg
            have h0 := (relDistToSet_eq_zero_iff g (juntaDegFamily_nonempty _ _ G d)).mpr hg
            change juntaDegDist d g = 0 at h0
            linarith
          rw [juntaDegTesterAux_zero, rejectProb_bruteForceJuntaTester]
          simp only [eq_false hnot_deg, ↓reduceIte]
          dsimp only [θ]; rw [Finset.range_zero, Finset.prod_empty, one_mul]
          calc juntaEpsSmall ψ s d * juntaEps0 ψ s d
            _ ≤ 1 * 1 := mul_le_mul hεs_le1 (hε0_le_ε1.trans hε1_le1) hε0_pos.le (by norm_num)
            _ = 1 := one_mul 1
      | succ t ih =>
          intro g hgt_g
          rw [rejectProb_juntaDegTesterAux_succ hk t g]
          let Step := Fin (k + t + 1) × Fin (k + t) × Equiv.Perm (ZMod s)
          let GoodStep := Finset.univ.filter fun p : Step ↦
            juntaEps0 ψ s d < juntaDegDist d (g ∘ stepEmbed p.1 p.2.1 p.2.2)
          have hgood_frac :
              (1 - ((k : ℝ) ^ 2) / (2 * ((k + t + 1 : ℕ) : ℝ) * ((k + t : ℕ) : ℝ))) ≤
                (GoodStep.card : ℝ) / (Fintype.card Step : ℝ) := by
            have hbad := lemma_3_2_large_distance hs g hgt_g
            have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Step))
              (p := fun p : Step ↦
                juntaDegDist d (g ∘ stepEmbed p.1 p.2.1 p.2.2) ≤ juntaEps0 ψ s d)
            have hGood_eq : GoodStep = Finset.univ.filter (fun p : Step ↦
                ¬ juntaDegDist d (g ∘ stepEmbed p.1 p.2.1 p.2.2) ≤ juntaEps0 ψ s d) := by
              ext p; simp [GoodStep, not_le]
            rw [← hGood_eq, Finset.card_univ] at hc
            have hStep_pos : (0 : ℝ) < (Fintype.card Step : ℝ) := by
              have : Nonempty Step := ⟨(0, ⟨0, by omega⟩, Equiv.refl _)⟩
              exact_mod_cast Fintype.card_pos
            have hsum1 : ((Finset.univ.filter fun p : Step ↦
                  juntaDegDist d (g ∘ stepEmbed p.1 p.2.1 p.2.2) ≤ juntaEps0 ψ s d).card : ℝ) /
                  (Fintype.card Step : ℝ) +
                (GoodStep.card : ℝ) / (Fintype.card Step : ℝ) = 1 := by
              rw [← add_div, div_eq_one_iff_eq hStep_pos.ne']
              exact_mod_cast hc
            linarith
          have hper_good : ∀ p ∈ GoodStep,
              θ t * (juntaEpsSmall ψ s d * juntaEps0 ψ s d) ≤
                (juntaDegTesterAux s d k hk G t).rejectProb
                  (g ∘ stepEmbed p.1 p.2.1 p.2.2) := by
            intro p hp
            have hgt0 := (Finset.mem_filter.mp hp).2
            let g' := g ∘ stepEmbed p.1 p.2.1 p.2.2
            by_cases hgt1 : juntaEps1 ψ s d < juntaDegDist d g'
            · exact ih g' hgt1
            · push Not at hgt1
              rcases Nat.eq_zero_or_pos t with rfl | ht_pos
              · have hnot : ¬ IsJuntaDegreeLE d g' := by
                  intro hg'
                  have h0 := (relDistToSet_eq_zero_iff g' (juntaDegFamily_nonempty _ _ G d)).mpr hg'
                  change juntaDegDist d g' = 0 at h0
                  linarith
                rw [juntaDegTesterAux_zero, rejectProb_bruteForceJuntaTester]
                dsimp only [g'] at hnot
                simp only [eq_false hnot, ↓reduceIte]
                calc θ 0 * (juntaEpsSmall ψ s d * juntaEps0 ψ s d)
                  _ ≤ 1 * (1 * 1) := mul_le_mul (hθ_bounds 0).2
                      (mul_le_mul hεs_le1 (hε0_le_ε1.trans hε1_le1) hε0_pos.le (by norm_num))
                      (by positivity) (by norm_num)
                  _ = 1 := by ring
              · have hsm := lemma_3_1_small_distance hψ256 hs ht_pos g' hgt1
                calc θ t * (juntaEpsSmall ψ s d * juntaEps0 ψ s d)
                  _ ≤ 1 * (juntaEpsSmall ψ s d * juntaDegDist d g') :=
                      mul_le_mul (hθ_bounds t).2
                        (mul_le_mul_of_nonneg_left hgt0.le hεs_pos.le)
                        (by positivity) (by norm_num)
                  _ = juntaEpsSmall ψ s d * juntaDegDist d g' := one_mul _
                  _ ≤ _ := hsm
          have hθ_succ : θ (t + 1) =
              (1 - ((k : ℝ) ^ 2) / (2 * ((k + t + 1 : ℕ) : ℝ) * ((k + t : ℕ) : ℝ))) * θ t := by
            dsimp [θ]; rw [Finset.prod_range_succ, mul_comm]
          have hθ_nn : 0 ≤ θ t := le_trans (by positivity) (hθ_bounds t).1
          rw [hθ_succ]
          calc (1 - ((k : ℝ) ^ 2) / (2 * ((k + t + 1 : ℕ) : ℝ) * ((k + t : ℕ) : ℝ))) * θ t *
                (juntaEpsSmall ψ s d * juntaEps0 ψ s d)
            _ ≤ ((GoodStep.card : ℝ) / (Fintype.card Step : ℝ)) *
                  (θ t * (juntaEpsSmall ψ s d * juntaEps0 ψ s d)) := by
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_right hgood_frac (by positivity)
            _ = (1 / (Fintype.card Step : ℝ)) *
                  ∑ _p ∈ GoodStep, (θ t * (juntaEpsSmall ψ s d * juntaEps0 ψ s d)) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ (1 / (Fintype.card Step : ℝ)) *
                  ∑ p ∈ GoodStep,
                    (juntaDegTesterAux s d k hk G t).rejectProb
                      (g ∘ stepEmbed p.1 p.2.1 p.2.2) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_good) (by positivity)
            _ ≤ _ :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ ↦ NonAdaptiveTester.rejectProb_nonneg _ _))
                  (by positivity)
    subst hkt₀
    have hacc_eq : (juntaDegTester s d k (k + t₀) hk G).acceptProb f =
        (juntaDegTesterAux s d k hk G t₀).acceptProb f :=
      acceptProb_juntaDegTester_add hk ht₀_pos f
    have hrej_eq : (juntaDegTester s d k (k + t₀) hk G).rejectProb f =
        (juntaDegTesterAux s d k hk G t₀).rejectProb f := by
      rw [NonAdaptiveTester.rejectProb_eq_one_sub_acceptProb,
        NonAdaptiveTester.rejectProb_eq_one_sub_acceptProb, hacc_eq]
    refine ⟨fun hf ↦ by
      rw [hacc_eq]
      exact acceptProb_juntaDegTesterAux_of_isJuntaDegreeLE hk t₀ hf, ?_⟩
    rw [hrej_eq]
    by_cases hsm_case : juntaDegDist d f ≤ juntaEps1 ψ s d
    · calc juntaTestRate s d * juntaDegDist d f
        _ ≤ juntaEpsSmall ψ s d * juntaDegDist d f :=
            mul_le_mul_of_nonneg_right hrate_le_small (relDistToSet_nonneg _ _)
        _ ≤ (juntaDegTesterAux s d k hk G t₀).rejectProb f :=
            lemma_3_1_small_distance hψ256 hs ht₀_pos f hsm_case
    · push Not at hsm_case
      have hδ_le1 : juntaDegDist d f ≤ 1 :=
        relDistToSet_le_one f (juntaDegFamily_nonempty _ _ G d)
      calc juntaTestRate s d * juntaDegDist d f
        _ ≤ juntaTestRate s d * 1 :=
            mul_le_mul_of_nonneg_left hδ_le1 (juntaTestRate_pos hs).le
        _ = ((1 / 4 : ℝ)) ^ k * (juntaEpsSmall ψ s d * juntaEps0 ψ s d) := by
            unfold juntaTestRate; ring
        _ ≤ θ t₀ * (juntaEpsSmall ψ s d * juntaEps0 ψ s d) :=
            mul_le_mul_of_nonneg_right (hθ_bounds t₀).1 (by positivity)
        _ ≤ (juntaDegTesterAux s d k hk G t₀).rejectProb f :=
            hlarge_ind t₀ f hsm_case

end Papers.arxiv_2305_04983
