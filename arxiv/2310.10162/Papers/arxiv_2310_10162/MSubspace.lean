module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Polujan, Enes Pasalic, Sadmir
   Kudin, Fengrong Zhang, "Bent functions satisfying the dual bent condition and permutations
   with the $(\mathcal{A}_m)$ property", arXiv:2310.10162, https://arxiv.org/abs/2310.10162.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10162.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# $\mathcal{M}$-Subspaces, Dillon's Criterion, and 4-Concatenation Outside $\mathcal{M}^{\#}$

This module formalizes the paper-specific $\mathcal{M}$-subspace uniqueness and 4-concatenation
results of Polujan, Pasalic, Kudin, and Zhang, *Bent functions satisfying the dual bent condition
and permutations with the $(\mathcal{A}_m)$ property* (`arXiv:2310.10162v1`), inside
`namespace Papers.«arxiv-2310.10162»` under standard Lean axioms:

1. **Dillon's second-order derivative criterion** (Lemma 1,
   [Dillon 1974, p. 102]): `dillon_criterion_mmCompletedClass`, delegating directly to
   `BooleanFunction.mem_mmCompletedClass_iff`.
2. **Uniqueness of the canonical $\mathcal{M}$-subspace under property $(P_1)$**
   ([PPKZ2023, Theorem 3.1]): `eq_canonicalMSubspace_of_hasPropertyP1`, delegating via
   `hasPropertyP1_iff_hasPropP1Star` to
   `BooleanFunction.eq_canonicalEqualMSubspace_of_hasPropP1_of_bijective`.
3. **Common $(m - 1)$-dimensional $\mathcal{M}$-subspaces of 4-concatenations**
   (Proposition 3): `embedFirstN` and
   `exists_common_isMSubspace_of_concat4`.
4. **Sufficient non-cancellation conditions for $f_1 \mathbin{\|} f_2 \mathbin{\|} f_3
   \mathbin{\|} f_4 \notin \mathcal{M}^{\#}$** (Theorem 1.2):
   `not_mem_mmCompletedClass_concat4_of_common_subspace_cond` and
   `not_mem_mmCompletedClass_concat4_of_sharing_subspace`.

General $\mathcal{M}$-subspace prerequisites (`finrank_le_of_isBentZMod2_of_isMSubspace`,
`isBentZMod2_of_mem_mmCompletedClass`, `mem_mmCompletedClass_iff`, and
`eq_canonicalEqualMSubspace_of_hasPropP1_of_bijective`) are imported from
`PaperLib.Combinatorics.BooleanFunction.MaioranaMcFarland`.

## Main declarations

- `Papers.«arxiv-2310.10162».dillon_criterion_mmCompletedClass`: Lemma 1 (Dillon's criterion).
- `Papers.«arxiv-2310.10162».eq_canonicalMSubspace_of_hasPropertyP1`: canonical
  $\mathcal{M}$-subspace uniqueness under $(P_1)$ ([PPKZ2023, Theorem 3.1]).
- `Papers.«arxiv-2310.10162».embedFirstN`,
  `Papers.«arxiv-2310.10162».exists_common_isMSubspace_of_concat4`: Proposition 3.
- `Papers.«arxiv-2310.10162».not_mem_mmCompletedClass_concat4_of_common_subspace_cond`,
  `Papers.«arxiv-2310.10162».not_mem_mmCompletedClass_concat4_of_sharing_subspace`: Theorem 1.2.

## Source correspondence

`final_v3_dual-bent_CCDS-BFA_submission.tex` (`arXiv:2310.10162v1`):

- Section 1.1, Lemma 1: `dillon_criterion_mmCompletedClass`.
- Section 1.2, Theorem 1.2:
  `not_mem_mmCompletedClass_concat4_of_common_subspace_cond`,
  `not_mem_mmCompletedClass_concat4_of_sharing_subspace`.
- Section 3, Proposition 3 and [PPKZ2023, Theorem 3.1]:
  `exists_common_isMSubspace_of_concat4`, `eq_canonicalMSubspace_of_hasPropertyP1`.
-/

public section

namespace Papers.arxiv_2310_10162

open BooleanFunction

/-! ### 1. Dillon's Second-Order Derivative Criterion -/

section DillonCriterion

/-- Dillon's second-order derivative criterion ([Dillon 1974, p. 102]): a bent Boolean function
$f \in \mathcal{B}_{2m}$ belongs to the completed Maiorana–McFarland class $\mathcal{M}^{\#}$ if
and only if there exists an $m$-dimensional $\mathcal{M}$-subspace $U \le \mathbb{F}_2^{2m}$ of
$f$. -/
theorem dillon_criterion_mmCompletedClass {m : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf : IsBentZMod2 f) :
    f ∈ mmCompletedClass m ↔
      ∃ U : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) U = m ∧ IsMSubspace f U := by
  rw [mem_mmCompletedClass_iff, and_iff_right hf]

end DillonCriterion

/-! ### 2. Canonical $\mathcal{M}$-Subspace Uniqueness and 4-Concatenation Subspaces -/

section ConcatenationSubspaces

/-- Uniqueness of the canonical $\mathcal{M}$-subspace under property $(P_1)$: if $m \ge 2$ and a
permutation $\pi$ of $\mathbb{F}_2^m$ satisfies `HasPropertyP1`, then every $m$-dimensional
$\mathcal{M}$-subspace of $f(x, y) = x \cdot \pi(y) + h(y)$ equals the canonical
$\mathcal{M}$-subspace $\mathbb{F}_2^m \times \{0_m\}$. -/
theorem eq_canonicalMSubspace_of_hasPropertyP1 {m : ℕ} (hm : 2 ≤ m)
    (π : Equiv.Perm (Fin m → ZMod 2)) (hπ : HasPropertyP1 π)
    (h : (Fin m → ZMod 2) → ZMod 2)
    {U : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)}
    (hUdim : Module.finrank (ZMod 2) U = m)
    (hUM : IsMSubspace (equalMMForm π h) U) :
    U = canonicalEqualMSubspace m := by
  exact eq_canonicalEqualMSubspace_of_hasPropP1_of_bijective hm
    (hasPropertyP1_iff_hasPropP1Star.mp hπ) π.bijective h hUdim hUM

/-- Embed $\mathbb{F}_2^n$ into $\mathbb{F}_2^{n+2}$ as $V \times \{(0, 0)\}$ via
`(splitLastTwo n).symm (x, 0, 0)`. -/
def embedFirstN (n : ℕ) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n + 2) → ZMod 2) :=
  (splitLastTwo n).symm.toLinearMap.comp
    (LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (ZMod 2 × ZMod 2))

/-- Definitional unfolding of `embedFirstN`. -/
lemma embedFirstN_def (n : ℕ) :
    embedFirstN n =
      (splitLastTwo n).symm.toLinearMap.comp
        (LinearMap.inl (ZMod 2) (Fin n → ZMod 2) (ZMod 2 × ZMod 2)) := by rfl

@[simp, grind =]
lemma embedFirstN_apply (n : ℕ) (x : Fin n → ZMod 2) :
    embedFirstN n x = (splitLastTwo n).symm (x, 0, 0) := by rfl

/-- `embedFirstN n` is injective. -/
lemma embedFirstN_injective (n : ℕ) : Function.Injective (embedFirstN n) := by
  intro x y h
  rw [embedFirstN_apply, embedFirstN_apply] at h
  exact congrArg Prod.fst ((splitLastTwo n).symm.injective h)

/-- Let $f_1, f_2, f_3, f_4 \in \mathcal{B}_{2m}$ be four Boolean functions (not necessarily bent)
with $m \ge 1$, and let $W \le \mathbb{F}_2^{2m+2}$ be an $(m + 1)$-dimensional
$\mathcal{M}$-subspace of $f = f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4$. Then there
exists an $(m - 1)$-dimensional subspace $V \le \mathbb{F}_2^{2m}$ such that
$V \times \{(0, 0)\} \le W$ and $V$ is a common $\mathcal{M}$-subspace of $f_1, f_2, f_3, f_4$. -/
theorem exists_common_isMSubspace_of_concat4 {m : ℕ} (hm : 1 ≤ m)
    {f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2}
    {W : Submodule (ZMod 2) (Fin (2 * m + 2) → ZMod 2)}
    (hWdim : Module.finrank (ZMod 2) W = m + 1)
    (hWM : IsMSubspace (concat4 f₁ f₂ f₃ f₄) W) :
    ∃ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
      Module.finrank (ZMod 2) V = m - 1 ∧
      Submodule.map (embedFirstN (2 * m)) V ≤ W ∧
      IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V := by
  rw [isMSubspace_iff_apply] at hWM
  let projLast : W →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    (LinearMap.snd (ZMod 2) (Fin (2 * m) → ZMod 2) (ZMod 2 × ZMod 2)).comp
      ((splitLastTwo (2 * m)).toLinearMap.comp W.subtype)
  have hker_ge : m - 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker projLast) := by
    have hrt := LinearMap.finrank_range_add_finrank_ker projLast
    have hr_le : Module.finrank (ZMod 2) (LinearMap.range projLast) ≤ 2 := by
      calc Module.finrank (ZMod 2) (LinearMap.range projLast)
          ≤ Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) := Submodule.finrank_le _
        _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
    omega
  let fstW : W →ₗ[ZMod 2] (Fin (2 * m) → ZMod 2) :=
    (LinearMap.fst (ZMod 2) _ _).comp ((splitLastTwo (2 * m)).toLinearMap.comp W.subtype)
  let V' : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2) :=
    Submodule.map fstW (LinearMap.ker projLast)
  have hV'_dim : m - 1 ≤ Module.finrank (ZMod 2) V' := by
    have hinj : Function.Injective (fstW.domRestrict (LinearMap.ker projLast)) := by
      intro p₁ p₂ hp
      ext1; ext1
      apply (splitLastTwo (2 * m)).injective
      exact Prod.ext hp (p₁.2.trans p₂.2.symm)
    have hrt := LinearMap.finrank_range_add_finrank_ker (fstW.domRestrict (LinearMap.ker projLast))
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, LinearMap.range_domRestrict] at hrt
    change m - 1 ≤ Module.finrank (ZMod 2) (Submodule.map fstW (LinearMap.ker projLast))
    omega
  have hV'_emb : Submodule.map (embedFirstN (2 * m)) V' ≤ W := by
    rintro z ⟨x, ⟨w, hwker, rfl⟩, rfl⟩
    have hw2 : (splitLastTwo (2 * m) w.1).2 = (0, 0) := hwker
    have hw_eq : (splitLastTwo (2 * m)).symm ((splitLastTwo (2 * m) w.1).1, 0, 0) = w.1 := by
      rw [← hw2]; exact (splitLastTwo (2 * m)).symm_apply_apply w.1
    rw [embedFirstN_apply]
    change (splitLastTwo (2 * m)).symm ((splitLastTwo (2 * m) w.1).1, 0, 0) ∈ W
    rw [hw_eq]
    exact w.2
  have hV'_M : IsMSubspace f₁ V' ∧ IsMSubspace f₂ V' ∧ IsMSubspace f₃ V' ∧ IsMSubspace f₄ V' := by
    have hcoset : ∀ (y₁ y₂ : ZMod 2) (a b : Fin (2 * m) → ZMod 2),
        a ∈ V' → b ∈ V' → ∀ x : Fin (2 * m) → ZMod 2,
          secondDeriv a b (fun u ↦ concat4 f₁ f₂ f₃ f₄ ((splitLastTwo (2 * m)).symm (u, y₁, y₂)))
            x = 0 := by
      intro y₁ y₂ a b ha hb x
      have haW : embedFirstN (2 * m) a ∈ W := hV'_emb ⟨a, ha, rfl⟩
      have hbW : embedFirstN (2 * m) b ∈ W := hV'_emb ⟨b, hb, rfl⟩
      have h0 := hWM (embedFirstN (2 * m) a) haW (embedFirstN (2 * m) b) hbW
        ((splitLastTwo (2 * m)).symm (x, y₁, y₂))
      rw [secondDeriv_apply] at h0 ⊢
      simp only [embedFirstN_apply, ← map_add, Prod.mk_add_mk, add_zero] at h0
      exact h0
    have hfn00 : (fun u ↦ concat4 f₁ f₂ f₃ f₄ ((splitLastTwo (2 * m)).symm (u, 0, 0))) = f₁ :=
      funext (concat4_symm_zero_zero f₁ f₂ f₃ f₄)
    have hfn01 : (fun u ↦ concat4 f₁ f₂ f₃ f₄ ((splitLastTwo (2 * m)).symm (u, 0, 1))) = f₂ :=
      funext (concat4_symm_zero_one f₁ f₂ f₃ f₄)
    have hfn10 : (fun u ↦ concat4 f₁ f₂ f₃ f₄ ((splitLastTwo (2 * m)).symm (u, 1, 0))) = f₃ :=
      funext (concat4_symm_one_zero f₁ f₂ f₃ f₄)
    have hfn11 : (fun u ↦ concat4 f₁ f₂ f₃ f₄ ((splitLastTwo (2 * m)).symm (u, 1, 1))) = f₄ :=
      funext (concat4_symm_one_one f₁ f₂ f₃ f₄)
    refine ⟨isMSubspace_iff_apply.mpr ?_, isMSubspace_iff_apply.mpr ?_,
      isMSubspace_iff_apply.mpr ?_, isMSubspace_iff_apply.mpr ?_⟩
    · intro a ha b hb x; rw [← hfn00]; exact hcoset 0 0 a b ha hb x
    · intro a ha b hb x; rw [← hfn01]; exact hcoset 0 1 a b ha hb x
    · intro a ha b hb x; rw [← hfn10]; exact hcoset 1 0 a b ha hb x
    · intro a ha b hb x; rw [← hfn11]; exact hcoset 1 1 a b ha hb x
  let k := Module.finrank (ZMod 2) V'
  let bV' : Module.Basis (Fin k) (ZMod 2) V' := Module.finBasis (ZMod 2) V'
  let emb : Fin (m - 1) ↪ Fin k :=
    ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let fvec : Fin (m - 1) → (Fin (2 * m) → ZMod 2) := fun i ↦ (bV' (emb i) : Fin (2 * m) → ZMod 2)
  have hli : LinearIndependent (ZMod 2) fvec :=
    (bV'.linearIndependent.comp emb emb.injective).map' V'.subtype (Submodule.ker_subtype V')
  let V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2) := Submodule.span (ZMod 2) (Set.range fvec)
  have hV_le : V ≤ V' := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (bV' (emb i)).2)
  have hV_dim : Module.finrank (ZMod 2) V = m - 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨V, hV_dim, (Submodule.map_mono hV_le).trans hV'_emb,
    hV'_M.1.mono hV_le, hV'_M.2.1.mono hV_le, hV'_M.2.2.1.mono hV_le, hV'_M.2.2.2.mono hV_le⟩

/-- Let $f_1, f_2, f_3, f_4 \in \mathcal{B}_{2m}$ be Boolean functions such that $f_1$ is bent and
$f = f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4 \in \mathcal{B}_{2(m+1)}$ is bent. If
for every $(m - 1)$-dimensional common $\mathcal{M}$-subspace $V \le \mathbb{F}_2^{2m}$ of
$f_1, f_2, f_3, f_4$ and every $v \in \mathbb{F}_2^{2m}$ there exist
$u^{(1)}, u^{(2)}, u^{(3)} \in V$ satisfying the three non-cancellation conditions `(1)`–`(3)`,
then $f \notin \mathcal{M}^{\#}$. -/
theorem not_mem_mmCompletedClass_concat4_of_common_subspace_cond {m : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf₁bent : IsBentZMod2 f₁)
    (hfbent : IsBentZMod2 (concat4 f₁ f₂ f₃ f₄))
    (hcond : ∀ (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)),
      Module.finrank (ZMod 2) V = m - 1 →
      IsMSubspace f₁ V → IsMSubspace f₂ V → IsMSubspace f₃ V → IsMSubspace f₄ V →
      ∀ v : Fin (2 * m) → ZMod 2,
        (∃ u₁ ∈ V, (∃ x, firstDeriv u₁ f₁ x + firstDeriv u₁ f₂ (x + v) ≠ 0) ∨
          (∃ x, firstDeriv u₁ f₃ x + firstDeriv u₁ f₄ (x + v) ≠ 0)) ∧
        (∃ u₂ ∈ V, (∃ x, firstDeriv u₂ f₁ x + firstDeriv u₂ f₃ (x + v) ≠ 0) ∨
          (∃ x, firstDeriv u₂ f₂ x + firstDeriv u₂ f₄ (x + v) ≠ 0)) ∧
        (∃ u₃ ∈ V, (∃ x, firstDeriv u₃ f₂ x + firstDeriv u₃ f₃ (x + v) ≠ 0) ∨
          (∃ x, firstDeriv u₃ f₁ x + firstDeriv u₃ f₄ (x + v) ≠ 0))) :
    concat4 f₁ f₂ f₃ f₄ ∉ mmCompletedClass (m + 1) := by
  intro hfMM
  rcases (dillon_criterion_mmCompletedClass hfbent).mp hfMM with ⟨W, hWdim, hWM⟩
  by_cases hm0 : m = 0
  · subst hm0
    have ⟨⟨u₁, hu₁, h1⟩, _⟩ := hcond ⊥ (by simp)
      (isMSubspace_bot f₁) (isMSubspace_bot f₂) (isMSubspace_bot f₃) (isMSubspace_bot f₄) 0
    have hu0 : u₁ = 0 := hu₁
    subst hu0
    rcases h1 with ⟨x, hx⟩ | ⟨x, hx⟩ <;> simp at hx
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    obtain ⟨V, hVdim, hVW, hVf₁, hVf₂, hVf₃, hVf₄⟩ :=
      exists_common_isMSubspace_of_concat4 hm hWdim hWM
    rw [isMSubspace_iff_apply] at hWM
    let projLast : W →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
      (LinearMap.snd (ZMod 2) (Fin (2 * m) → ZMod 2) (ZMod 2 × ZMod 2)).comp
        ((splitLastTwo (2 * m)).toLinearMap.comp W.subtype)
    have hproj_ne_zero : ∃ w : W, projLast w ≠ 0 := by
      by_contra! hall0
      let fstW : W →ₗ[ZMod 2] (Fin (2 * m) → ZMod 2) :=
        (LinearMap.fst (ZMod 2) _ _).comp ((splitLastTwo (2 * m)).toLinearMap.comp W.subtype)
      have hinj : Function.Injective fstW := by
        intro p₁ p₂ hp
        ext1
        apply (splitLastTwo (2 * m)).injective
        exact Prod.ext hp ((hall0 p₁).trans (hall0 p₂).symm)
      let Ubig : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2) := LinearMap.range fstW
      have hUbig_dim : Module.finrank (ZMod 2) Ubig = m + 1 := by
        have hrt := LinearMap.finrank_range_add_finrank_ker fstW
        rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, hWdim] at hrt
        exact hrt
      have hUbig_M : IsMSubspace f₁ Ubig := by
        rw [isMSubspace_iff_apply]
        rintro a ⟨w₁, rfl⟩ b ⟨w₂, rfl⟩ x
        have hw₁_eq : w₁.1 = (splitLastTwo (2 * m)).symm (fstW w₁, 0, 0) := by
          apply (splitLastTwo (2 * m)).injective
          rw [LinearEquiv.apply_symm_apply]
          exact Prod.ext rfl (hall0 w₁)
        have hw₂_eq : w₂.1 = (splitLastTwo (2 * m)).symm (fstW w₂, 0, 0) := by
          apply (splitLastTwo (2 * m)).injective
          rw [LinearEquiv.apply_symm_apply]
          exact Prod.ext rfl (hall0 w₂)
        have h0 := hWM w₁.1 w₁.2 w₂.1 w₂.2 ((splitLastTwo (2 * m)).symm (x, 0, 0))
        rw [hw₁_eq, hw₂_eq, secondDeriv_apply] at h0
        simp only [← map_add, Prod.mk_add_mk, add_zero] at h0
        have hc00 : ∀ u : Fin (2 * m) → ZMod 2,
            concat4 f₁ f₂ f₃ f₄ ((splitLastTwo (2 * m)).symm (u, 0, 0)) = f₁ u :=
          concat4_symm_zero_zero f₁ f₂ f₃ f₄
        rw [hc00, hc00, hc00, hc00] at h0
        rwa [secondDeriv_apply]
      have hle := finrank_le_of_isBentZMod2_of_isMSubspace hf₁bent hUbig_M
      omega
    rcases hproj_ne_zero with ⟨w, hw_ne⟩
    set v : Fin (2 * m) → ZMod 2 := (splitLastTwo (2 * m) w.1).1
    set c₁ : ZMod 2 := (projLast w).1
    set c₂ : ZMod 2 := (projLast w).2
    have hw_eq : w.1 = (splitLastTwo (2 * m)).symm (v, c₁, c₂) :=
      ((splitLastTwo (2 * m)).symm_apply_apply w.1).symm
    have hvan : ∀ u ∈ V, ∀ (x : Fin (2 * m) → ZMod 2) (y₁ y₂ : ZMod 2),
        concat4 f₁ f₂ f₃ f₄ ((splitLastTwo (2 * m)).symm (x + v + u, y₁ + c₁, y₂ + c₂)) +
          concat4 f₁ f₂ f₃ f₄ ((splitLastTwo (2 * m)).symm (x + u, y₁, y₂)) +
          concat4 f₁ f₂ f₃ f₄ ((splitLastTwo (2 * m)).symm (x + v, y₁ + c₁, y₂ + c₂)) +
          concat4 f₁ f₂ f₃ f₄ ((splitLastTwo (2 * m)).symm (x, y₁, y₂)) = 0 := by
      intro u hu x y₁ y₂
      have huW : embedFirstN (2 * m) u ∈ W := hVW ⟨u, hu, rfl⟩
      have h0 := hWM (embedFirstN (2 * m) u) huW w.1 w.2
        ((splitLastTwo (2 * m)).symm (x, y₁, y₂))
      rw [embedFirstN_apply, hw_eq, secondDeriv_apply] at h0
      simpa only [← map_add, Prod.mk_add_mk, add_zero, zero_add] using h0
    have ⟨hC1, hC2, hC3⟩ := hcond V hVdim hVf₁ hVf₂ hVf₃ hVf₄ v
    have hc_ne : ¬ (c₁ = 0 ∧ c₂ = 0) := fun ⟨h1, h2⟩ ↦ hw_ne (Prod.ext h1 h2)
    have hc1 : c₁ = 0 ∨ c₁ = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c₁
    have hc2 : c₂ = 0 ∨ c₂ = 1 := (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c₂
    rcases hc1 with hc10 | hc11 <;> rcases hc2 with hc20 | hc21
    · exact hc_ne ⟨hc10, hc20⟩
    · rcases hC1 with ⟨u, hu, ⟨x, hx⟩ | ⟨x, hx⟩⟩
      · apply hx
        have h0 := hvan u hu x 0 0
        rw [hc10, hc21] at h0
        simp only [add_zero, zero_add, concat4_symm_zero_zero, concat4_symm_zero_one] at h0
        rw [firstDeriv_apply, firstDeriv_apply]
        have h' : f₁ (x + u) + f₁ x + (f₂ (x + v + u) + f₂ (x + v)) =
            f₂ (x + v + u) + f₁ (x + u) + f₂ (x + v) + f₁ x := by ring
        rwa [h']
      · apply hx
        have h0 := hvan u hu x 1 0
        rw [hc10, hc21] at h0
        simp only [add_zero, zero_add, concat4_symm_one_zero, concat4_symm_one_one] at h0
        rw [firstDeriv_apply, firstDeriv_apply]
        have h' : f₃ (x + u) + f₃ x + (f₄ (x + v + u) + f₄ (x + v)) =
            f₄ (x + v + u) + f₃ (x + u) + f₄ (x + v) + f₃ x := by ring
        rwa [h']
    · rcases hC2 with ⟨u, hu, ⟨x, hx⟩ | ⟨x, hx⟩⟩
      · apply hx
        have h0 := hvan u hu x 0 0
        rw [hc11, hc20] at h0
        simp only [add_zero, zero_add, concat4_symm_zero_zero, concat4_symm_one_zero] at h0
        rw [firstDeriv_apply, firstDeriv_apply]
        have h' : f₁ (x + u) + f₁ x + (f₃ (x + v + u) + f₃ (x + v)) =
            f₃ (x + v + u) + f₁ (x + u) + f₃ (x + v) + f₁ x := by ring
        rwa [h']
      · apply hx
        have h0 := hvan u hu x 0 1
        rw [hc11, hc20] at h0
        simp only [add_zero, zero_add, concat4_symm_zero_one, concat4_symm_one_one] at h0
        rw [firstDeriv_apply, firstDeriv_apply]
        have h' : f₂ (x + u) + f₂ x + (f₄ (x + v + u) + f₄ (x + v)) =
            f₄ (x + v + u) + f₂ (x + u) + f₄ (x + v) + f₂ x := by ring
        rwa [h']
    · rcases hC3 with ⟨u, hu, ⟨x, hx⟩ | ⟨x, hx⟩⟩
      · apply hx
        have h0 := hvan u hu x 0 1
        rw [hc11, hc21] at h0
        have h11 : (1 : ZMod 2) + 1 = 0 := rfl
        simp only [zero_add, h11, concat4_symm_zero_one, concat4_symm_one_zero] at h0
        rw [firstDeriv_apply, firstDeriv_apply]
        have h' : f₂ (x + u) + f₂ x + (f₃ (x + v + u) + f₃ (x + v)) =
            f₃ (x + v + u) + f₂ (x + u) + f₃ (x + v) + f₂ x := by ring
        rwa [h']
      · apply hx
        have h0 := hvan u hu x 0 0
        rw [hc11, hc21] at h0
        simp only [zero_add, concat4_symm_zero_zero, concat4_symm_one_one] at h0
        rw [firstDeriv_apply, firstDeriv_apply]
        have h' : f₁ (x + u) + f₁ x + (f₄ (x + v + u) + f₄ (x + v)) =
            f₄ (x + v + u) + f₁ (x + u) + f₄ (x + v) + f₁ x := by ring
        rwa [h']

/-- If $f_1, f_2, f_3, f_4 \in \mathcal{M}^{\#}$ share a unique $m$-dimensional
$\mathcal{M}$-subspace, $f = f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4 \in
\mathcal{B}_{2(m+1)}$ is bent, and every $(m - 1)$-dimensional common $\mathcal{M}$-subspace $V$
satisfies the three non-cancellation conditions `(1)`–`(3)` for all shifts
$v \in \mathbb{F}_2^{2m}$, then $f \notin \mathcal{M}^{\#}$ (specializing
`not_mem_mmCompletedClass_concat4_of_common_subspace_cond`). -/
theorem not_mem_mmCompletedClass_concat4_of_sharing_subspace {m : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hshared : f₁ ∈ mmCompletedClass m ∧ f₂ ∈ mmCompletedClass m ∧
      f₃ ∈ mmCompletedClass m ∧ f₄ ∈ mmCompletedClass m ∧
      ∃! U : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) U = m ∧
          IsMSubspace f₁ U ∧ IsMSubspace f₂ U ∧ IsMSubspace f₃ U ∧ IsMSubspace f₄ U)
    (hfbent : IsBentZMod2 (concat4 f₁ f₂ f₃ f₄))
    (hcond : ∀ (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)),
      Module.finrank (ZMod 2) V = m - 1 →
      IsMSubspace f₁ V → IsMSubspace f₂ V → IsMSubspace f₃ V → IsMSubspace f₄ V →
      ∀ v : Fin (2 * m) → ZMod 2,
        (∃ u₁ ∈ V, (∃ x, firstDeriv u₁ f₁ x + firstDeriv u₁ f₂ (x + v) ≠ 0) ∨
          (∃ x, firstDeriv u₁ f₃ x + firstDeriv u₁ f₄ (x + v) ≠ 0)) ∧
        (∃ u₂ ∈ V, (∃ x, firstDeriv u₂ f₁ x + firstDeriv u₂ f₃ (x + v) ≠ 0) ∨
          (∃ x, firstDeriv u₂ f₂ x + firstDeriv u₂ f₄ (x + v) ≠ 0)) ∧
        (∃ u₃ ∈ V, (∃ x, firstDeriv u₃ f₂ x + firstDeriv u₃ f₃ (x + v) ≠ 0) ∨
          (∃ x, firstDeriv u₃ f₁ x + firstDeriv u₃ f₄ (x + v) ≠ 0))) :
    concat4 f₁ f₂ f₃ f₄ ∉ mmCompletedClass (m + 1) := by
  exact not_mem_mmCompletedClass_concat4_of_common_subspace_cond
    (isBentZMod2_of_mem_mmCompletedClass hshared.1) hfbent hcond

end ConcatenationSubspaces

end Papers.arxiv_2310_10162
