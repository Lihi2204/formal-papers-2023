module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Freddie Manners, Terence Tao,
   "Sumsets and entropy revisited", arXiv:2306.13403, https://arxiv.org/abs/2306.13403, DOI:
   https://doi.org/10.1002/rsa.21252. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.EntropicRuzsaDistance

import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.StdBasis
import Papers.arxiv_2306_13403.RandomVariablesToSets

/-!
# Torsion-Free Doubling, Modulo-2 Reduction, and Lattice Preliminaries

This module formalizes Lemmas 7.1, 7.2, and 7.4 together with the lattice reduction and fiber
descent machinery from Section 7 of Green–Manners–Tao, *Sumsets and entropy revisited*
(`arXiv:2306.13403`).

## Main declarations

- `Papers.arxiv_2306_13403.entropicRuzsaDist_two_nsmul_right`: doubling-coordinate bound
  `d_ent(X, 2 • Y) ≤ 5 d_ent(X, Y)` for finitely supported random variables in a torsion-free
  abelian group.
- `Papers.arxiv_2306_13403.phiModTwo`, `Papers.arxiv_2306_13403.phiModTwo_surjective`, and
  `Papers.arxiv_2306_13403.pmfEntropy_map_phiModTwo_le`: modulo-2 projection
  `(Fin D → ℤ) →+ (Fin D → ZMod 2)` and entropy bound `H(φ(X)), H(φ(Y)) ≤ 10 d_ent(X, Y)`.
- `Papers.arxiv_2306_13403.exists_fiber_entropicRuzsaDist_le`: homomorphism fiber-selection
  inequality for uniform distributions on finite subsets.
- `Papers.arxiv_2306_13403.exists_lattice_reduction`,
  `Papers.arxiv_2306_13403.add_pmfEntropy_map_pos_of_span_top`,
  `Papers.arxiv_2306_13403.manners_fiber_step`,
  `Papers.arxiv_2306_13403.two_mul_card_sub_one_le_card_add_int`, and
  `Papers.arxiv_2306_13403.exists_eq_singleton_of_card_add_lt_three_halves`: lattice reduction,
  fiber descent, and `< 3 / 2` sumset singleton lemmas.

## Source correspondence

In `main.tex` (`arXiv:2306.13403`):
- Lemma 7.1: `entropicRuzsaDist_two_nsmul_right`.
- Lemma 7.2: `phiModTwo`, `pmfEntropy_map_phiModTwo_le`.
- Lemma 7.4: `exists_fiber_entropicRuzsaDist_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Pointwise Combinatorics.Additive
open Finset MeasureTheory Set InformationTheory

namespace Papers.arxiv_2306_13403

section TorsionFreeAndModTwo

private lemma two_nsmul_submod_one {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {p q : PMF G} (hp : p.support.Finite) (hq : q.support.Finite) :
    let ρ : PMF (G × G × G) := p.prod (q.prod q)
    pmfEntropy (p.subConv (q.map (2 • ·))) ≤
      pmfEntropy (q.subConv q) + pmfEntropy (ρ.map (fun t ↦ t.1 - t.2.1 - t.2.2)) -
        pmfEntropy q := by
  intro ρ
  have h2_inj : Function.Injective (fun y : G ↦ 2 • y) := fun y₁ y₂ h ↦
    ((AddCommute.all y₁ y₂).nsmul_right_inj (by decide : 2 ≠ 0)).1 h
  have hqq_fin : (q.prod q).support.Finite := by rw [PMF.support_prod]; exact hq.prod hq
  have hρ_fin : ρ.support.Finite := by
    rw [PMF.support_prod, PMF.support_prod]
    exact hp.prod (hq.prod hq)
  have hρ_ent : pmfEntropy ρ = pmfEntropy p + 2 * pmfEntropy q := by
    rw [pmfEntropy_prod hp hqq_fin, pmfEntropy_prod hq hq]
    ring
  have hρ_fst_snd1 : ρ.map (fun t ↦ (t.1, t.2.1)) = p.prod q := by
    change ρ.map (Prod.map id Prod.fst) = p.prod q
    dsimp only [ρ]
    rw [PMF.prod_map, PMF.map_id, PMF.prod_map_fst]
  have hρ_sub2 : ρ.map (fun t ↦ t.1 - 2 • t.2.1) = p.subConv (q.map (2 • ·)) := by
    rw [PMF.subConv_def]
    calc ρ.map (fun t ↦ t.1 - 2 • t.2.1)
        = (ρ.map (fun t ↦ (t.1, t.2.1))).map (fun xy ↦ xy.1 - 2 • xy.2) := by
          rw [PMF.map_comp]; rfl
      _ = (p.prod q).map (fun xy ↦ xy.1 - 2 • xy.2) := by rw [hρ_fst_snd1]
      _ = ((p.prod q).map (Prod.map id (2 • ·))).map (fun xy ↦ xy.1 - xy.2) := by
          rw [PMF.map_comp]; rfl
      _ = ((p.map id).prod (q.map (2 • ·))).map (fun xy ↦ xy.1 - xy.2) := by
          rw [PMF.prod_map]
      _ = (p.prod (q.map (2 • ·))).map (fun xy ↦ xy.1 - xy.2) := by rw [PMF.map_id]
  have hρ_subq : ρ.map (fun t ↦ t.2.1 - t.2.2) = q.subConv q := by
    rw [PMF.subConv_def, ← PMF.prod_map_snd p (q.prod q), PMF.map_comp]
    rfl
  let f₁ : G × G × G → G × G × G := fun t ↦ (t.1, t.2.1 - t.2.2, t.1 - 2 • t.2.1)
  have hf₁_inj : Function.Injective f₁ := by
    rintro ⟨x, y₁, y₂⟩ ⟨x', y₁', y₂'⟩ h
    simp only [f₁, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hy₁₂, h2⟩
    have hy₁ : y₁ = y₁' := h2_inj (by
      have hsub := congrArg (x - ·) h2
      simpa using hsub)
    subst hy₁
    have hy₂ : y₂ = y₂' := by
      have hsub := congrArg (y₁ - ·) hy₁₂
      simpa using hsub
    subst hy₂
    rfl
  let π₁ : PMF (G × G × G) := ρ.map f₁
  have hπ₁_fin : π₁.support.Finite := by
    rw [PMF.support_map]
    exact hρ_fin.image f₁
  have hsubmod₁ := pmfEntropy_submodularity hπ₁_fin
  have hπ₁_ent : pmfEntropy π₁ = pmfEntropy p + 2 * pmfEntropy q := by
    rw [← hρ_ent]
    exact pmfEntropy_map_of_injOn hf₁_inj.injOn
  have hπ₁_C : π₁.map (fun t ↦ t.2.2) = p.subConv (q.map (2 • ·)) := by
    dsimp only [π₁]
    rw [PMF.map_comp]
    exact hρ_sub2
  have hπ₁_AC : pmfEntropy (π₁.map (fun t ↦ (t.1, t.2.2))) = pmfEntropy p + pmfEntropy q := by
    let g : G × G → G × G := fun xy ↦ (xy.1, xy.1 - 2 • xy.2)
    have hg_inj : Function.Injective g := by
      rintro ⟨x, y⟩ ⟨x', y'⟩ h
      simp only [g, Prod.mk.injEq] at h
      rcases h with ⟨rfl, h2⟩
      have hy : y = y' := h2_inj (by
        have hsub := congrArg (x - ·) h2
        simpa using hsub)
      subst hy
      rfl
    have hmap : π₁.map (fun t ↦ (t.1, t.2.2)) = (p.prod q).map g := by
      dsimp only [π₁]
      rw [PMF.map_comp, ← hρ_fst_snd1, PMF.map_comp]
      rfl
    rw [hmap, pmfEntropy_map_of_injOn hg_inj.injOn, pmfEntropy_prod hp hq]
  have hπ₁_BC : pmfEntropy (π₁.map (fun t ↦ (t.2.1, t.2.2))) ≤
      pmfEntropy (q.subConv q) + pmfEntropy (ρ.map (fun t ↦ t.1 - t.2.1 - t.2.2)) := by
    let eBC : G × G ≃ G × G :=
      ⟨fun bc ↦ (bc.1, bc.2 + bc.1), fun u ↦ (u.1, u.2 - u.1),
        fun ⟨b, c⟩ ↦ by simp, fun ⟨u, v⟩ ↦ by simp⟩
    have hBC_fin : ((π₁.map (fun t ↦ (t.2.1, t.2.2))).map eBC).support.Finite := by
      rw [PMF.support_map, PMF.support_map]
      exact (hπ₁_fin.image _).image eBC
    have hsub := pmfEntropy_le_add_map_fst_snd hBC_fin
    rw [pmfEntropy_map_equiv eBC] at hsub
    have hfst : ((π₁.map (fun t ↦ (t.2.1, t.2.2))).map eBC).map Prod.fst = q.subConv q := by
      dsimp only [π₁]
      rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
      exact hρ_subq
    have hsnd : ((π₁.map (fun t ↦ (t.2.1, t.2.2))).map eBC).map Prod.snd =
        ρ.map (fun t ↦ t.1 - t.2.1 - t.2.2) := by
      dsimp only [π₁]
      rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
      congr 1
      funext ⟨x, y₁, y₂⟩
      dsimp [eBC, f₁]
      abel
    rw [hfst, hsnd] at hsub
    exact hsub
  rw [hπ₁_ent, hπ₁_C, hπ₁_AC] at hsubmod₁
  linarith

private lemma two_nsmul_submod_two {G : Type*} [AddCommGroup G]
    {p q : PMF G} (hp : p.support.Finite) (hq : q.support.Finite) :
    let ρ : PMF (G × G × G) := p.prod (q.prod q)
    pmfEntropy (ρ.map (fun t ↦ t.1 - t.2.1 - t.2.2)) ≤
      2 * entropicRuzsaDist p q + pmfEntropy q := by
  intro ρ
  have hqq_fin : (q.prod q).support.Finite := by rw [PMF.support_prod]; exact hq.prod hq
  have hρ_fin : ρ.support.Finite := by
    rw [PMF.support_prod, PMF.support_prod]
    exact hp.prod (hq.prod hq)
  have hρ_ent : pmfEntropy ρ = pmfEntropy p + 2 * pmfEntropy q := by
    rw [pmfEntropy_prod hp hqq_fin, pmfEntropy_prod hq hq]
    ring
  let f₂ : G × G × G ≃ G × G × G :=
    ⟨fun t ↦ (t.2.1, t.2.2, t.1 - t.2.1 - t.2.2),
      fun u ↦ (u.2.2 + u.1 + u.2.1, u.1, u.2.1),
      fun ⟨x, y₁, y₂⟩ ↦ by
        refine Prod.ext ?_ (Prod.ext rfl rfl)
        dsimp; abel,
      fun ⟨a, b, c⟩ ↦ by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        dsimp; abel⟩
  let π₂ : PMF (G × G × G) := ρ.map f₂
  have hπ₂_fin : π₂.support.Finite := by
    rw [PMF.support_map]
    exact hρ_fin.image f₂
  have hsubmod₂ := pmfEntropy_submodularity hπ₂_fin
  have hπ₂_ent : pmfEntropy π₂ = pmfEntropy p + 2 * pmfEntropy q := by
    rw [← hρ_ent]
    exact pmfEntropy_map_equiv f₂ ρ
  have hπ₂_C : π₂.map (fun u ↦ u.2.2) = ρ.map (fun t ↦ t.1 - t.2.1 - t.2.2) := by
    dsimp only [π₂]
    rw [PMF.map_comp]
    rfl
  let swap12 : G × G × G ≃ G × (G × G) :=
    ⟨fun t ↦ (t.2.1, (t.1, t.2.2)), fun u ↦ (u.2.1, u.1, u.2.2),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have hρ_swap12 : ρ.map swap12 = q.prod (p.prod q) := by
    classical
    ext ⟨y₁, x, y₂⟩
    rw [PMF.map_apply, tsum_eq_single (x, y₁, y₂) fun a ha ↦ by
      simp [show (y₁, (x, y₂)) ≠ swap12 a from fun h ↦ ha (swap12.eq_symm_apply.mpr h.symm)]]
    have hsw : (y₁, (x, y₂)) = swap12 (x, y₁, y₂) := rfl
    rw [ite_eq_left hsw]
    simp only [ρ, PMF.prod_apply]
    ring
  let swap13 : G × G × G ≃ G × (G × G) :=
    ⟨fun t ↦ (t.2.2, (t.1, t.2.1)), fun u ↦ (u.2.1, u.2.2, u.1),
      fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have hρ_swap13 : ρ.map swap13 = q.prod (p.prod q) := by
    classical
    ext ⟨y₂, x, y₁⟩
    rw [PMF.map_apply, tsum_eq_single (x, y₁, y₂) fun a ha ↦ by
      simp [show (y₂, (x, y₁)) ≠ swap13 a from fun h ↦ ha (swap13.eq_symm_apply.mpr h.symm)]]
    have hsw : (y₂, (x, y₁)) = swap13 (x, y₁, y₂) := rfl
    rw [ite_eq_left hsw]
    simp only [ρ, PMF.prod_apply]
    ring
  have hpq_fin : (p.subConv q).support.Finite := PMF.finite_support_subConv hp hq
  have hπ₂_AC : pmfEntropy (π₂.map (fun u ↦ (u.1, u.2.2))) =
      pmfEntropy q + pmfEntropy (p.subConv q) := by
    let eAC : G × G ≃ G × G :=
      ⟨fun ac ↦ (ac.1, ac.2 + ac.1), fun u ↦ (u.1, u.2 - u.1),
        fun ⟨a, c⟩ ↦ by simp, fun ⟨u, v⟩ ↦ by simp⟩
    have hmap : (π₂.map (fun u ↦ (u.1, u.2.2))).map eAC = q.prod (p.subConv q) := by
      dsimp only [π₂]
      rw [PMF.map_comp, PMF.map_comp, PMF.subConv_def,
        show q = q.map id from (PMF.map_id q).symm, ← PMF.prod_map, PMF.map_id,
        ← hρ_swap12, PMF.map_comp]
      congr 1
      funext ⟨x, y₁, y₂⟩
      simp only [Function.comp_apply, eAC, f₂, swap12, Equiv.coe_fn_mk, Prod.map_apply, id_eq]
      exact Prod.ext rfl (by simp only [sub_eq_add_neg]; abel)
    rw [← pmfEntropy_map_equiv eAC, hmap, pmfEntropy_prod hq hpq_fin]
  have hπ₂_BC : pmfEntropy (π₂.map (fun u ↦ (u.2.1, u.2.2))) =
      pmfEntropy q + pmfEntropy (p.subConv q) := by
    let eBC : G × G ≃ G × G :=
      ⟨fun bc ↦ (bc.1, bc.2 + bc.1), fun u ↦ (u.1, u.2 - u.1),
        fun ⟨b, c⟩ ↦ by simp, fun ⟨u, v⟩ ↦ by simp⟩
    have hmap : (π₂.map (fun u ↦ (u.2.1, u.2.2))).map eBC = q.prod (p.subConv q) := by
      dsimp only [π₂]
      rw [PMF.map_comp, PMF.map_comp, PMF.subConv_def,
        show q = q.map id from (PMF.map_id q).symm, ← PMF.prod_map, PMF.map_id,
        ← hρ_swap13, PMF.map_comp]
      congr 1
      funext ⟨x, y₁, y₂⟩
      simp only [Function.comp_apply, eBC, f₂, swap13, Equiv.coe_fn_mk, Prod.map_apply, id_eq]
      exact Prod.ext rfl (by simp only [sub_eq_add_neg]; abel)
    rw [← pmfEntropy_map_equiv eBC, hmap, pmfEntropy_prod hq hpq_fin]
  rw [hπ₂_ent, hπ₂_C, hπ₂_AC, hπ₂_BC] at hsubmod₂
  rw [entropicRuzsaDist_def]
  linarith

/-- **Doubling-coordinate bound for entropic Ruzsa distance**: for finitely supported random
variables $X, Y$ taking values in a torsion-free additive commutative group $G$,
$d_{\mathrm{ent}}(X, 2Y) \le 5\,d_{\mathrm{ent}}(X, Y)$. -/
theorem entropicRuzsaDist_two_nsmul_right {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {p q : PMF G} (hp : p.support.Finite) (hq : q.support.Finite) :
    entropicRuzsaDist p (q.map (2 • ·)) ≤ 5 * entropicRuzsaDist p q := by
  have h2_inj : Function.Injective (fun y : G ↦ 2 • y) := fun y₁ y₂ h ↦
    ((AddCommute.all y₁ y₂).nsmul_right_inj (by decide : 2 ≠ 0)).1 h
  have h2q_ent : pmfEntropy (q.map (2 • ·)) = pmfEntropy q :=
    pmfEntropy_map_of_injOn h2_inj.injOn
  have hineq₁ := two_nsmul_submod_one hp hq
  have hineq₂ := two_nsmul_submod_two hp hq
  have hqq_le : entropicRuzsaDist q q ≤ 2 * entropicRuzsaDist p q := by
    have htri := entropicRuzsaDist_triangle hq hp hq
    rw [entropicRuzsaDist_comm q p] at htri
    linarith
  have hdiff_le : (pmfEntropy q - pmfEntropy p) / 2 ≤ entropicRuzsaDist p q := by
    have habs := abs_pmfEntropy_sub_le_two_mul_entropicRuzsaDist hp hq
    rw [abs_le] at habs
    linarith
  have hqq_eq : pmfEntropy (q.subConv q) = entropicRuzsaDist q q + pmfEntropy q := by
    rw [entropicRuzsaDist_def]; ring
  rw [entropicRuzsaDist_def, h2q_ent]
  linarith

/-- Natural coordinatewise modulo-2 homomorphism `(Fin D → ℤ) →+ (Fin D → ZMod 2)`. -/
def phiModTwo {D : ℕ} : (Fin D → ℤ) →+ (Fin D → ZMod 2) where
  toFun x i := (x i : ZMod 2)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- Definitional unfolding of `phiModTwo`. -/
lemma phiModTwo_def {D : ℕ} (x : Fin D → ℤ) :
    phiModTwo x = fun i ↦ (x i : ZMod 2) := rfl

/-- Pointwise evaluation of `phiModTwo`. -/
@[simp, grind =]
lemma phiModTwo_apply {D : ℕ} (x : Fin D → ℤ) (i : Fin D) :
    phiModTwo x i = (x i : ZMod 2) := rfl

private lemma phiModTwo_two_nsmul {D : ℕ} (y : Fin D → ℤ) :
    phiModTwo (2 • y) = 0 := by
  ext i
  rw [phiModTwo_apply, two_nsmul, Pi.add_apply, Int.cast_add, Pi.zero_apply]
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, h2, zero_mul]

/-- The coordinatewise modulo-2 homomorphism `phiModTwo` is surjective. -/
theorem phiModTwo_surjective (D : ℕ) : Function.Surjective (phiModTwo (D := D)) := by
  intro w
  refine ⟨fun i ↦ ((w i).val : ℤ), ?_⟩
  ext i
  simp

/-- **Modulo-2 entropy bound**: for any finitely supported random variables $X, Y$ on $\mathbb{Z}^D$
and the natural projection $\phi : \mathbb{Z}^D \to (\mathbb{Z}/2\mathbb{Z})^D$, both
$H(\phi(X)) \le 10\,d_{\mathrm{ent}}(X, Y)$ and $H(\phi(Y)) \le 10\,d_{\mathrm{ent}}(X, Y)$. -/
theorem pmfEntropy_map_phiModTwo_le {D : ℕ} {p q : PMF (Fin D → ℤ)}
    (hp : p.support.Finite) (hq : q.support.Finite) :
    pmfEntropy (p.map phiModTwo) ≤ 10 * entropicRuzsaDist p q ∧
      pmfEntropy (q.map phiModTwo) ≤ 10 * entropicRuzsaDist p q := by
  have hsingle : ∀ {a b : PMF (Fin D → ℤ)}, a.support.Finite → b.support.Finite →
      pmfEntropy (a.map phiModTwo) ≤ 10 * entropicRuzsaDist a b := fun {a b} ha hb ↦ by
    let b2 : PMF (Fin D → ℤ) := b.map (2 • ·)
    have hb2_fin : b2.support.Finite := by
      rw [PMF.support_map]
      exact hb.image _
    have hproj := entropicRuzsaDist_map_addMonoidHom_le (phiModTwo (D := D)) ha hb2_fin
    have hb2_map : b2.map phiModTwo = PMF.pure 0 := by
      dsimp only [b2]
      rw [PMF.map_comp]
      have hcomp : (phiModTwo (D := D)) ∘ (2 • ·) = Function.const (Fin D → ℤ) 0 :=
        funext phiModTwo_two_nsmul
      rw [hcomp, PMF.map_const]
    rw [hb2_map, entropicRuzsaDist_pure_right] at hproj
    have hlem71 := entropicRuzsaDist_two_nsmul_right ha hb
    linarith
  refine ⟨hsingle hp hq, ?_⟩
  rw [entropicRuzsaDist_comm p q]
  exact hsingle hq hp

end TorsionFreeAndModTwo

section HomomorphismFiberSelection

private lemma pmf_map_apply_eq_filter_card {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq H] (φ : G →+ H) {A : Finset G} (hA : A.Nonempty) (x : H) :
    (PMF.uniformFinset A hA).map φ x =
      (#(A.filter fun a ↦ φ a = x) : ℝ≥0∞) * (#A : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_apply, tsum_eq_sum (s := A) fun b hb ↦ by
    simp [PMF.uniformFinset_apply_of_notMem hA hb]]
  rw [← nsmul_eq_mul, ← Finset.sum_const (#A : ℝ≥0∞)⁻¹, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  by_cases hax : φ a = x
  · rw [ite_eq_left hax.symm, ite_eq_left hax, PMF.uniformFinset_apply_of_mem hA ha]
  · rw [ite_eq_right (Ne.symm hax), ite_eq_right hax]

private lemma pmf_map_apply_ne_zero_iff {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq H] (φ : G →+ H) {A : Finset G} (hA : A.Nonempty) (x : H) :
    (PMF.uniformFinset A hA).map φ x ≠ 0 ↔ (A.filter fun a ↦ φ a = x).Nonempty := by
  rw [pmf_map_apply_eq_filter_card φ hA x, mul_ne_zero_iff]
  have hA_inv : (#A : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  simp [hA_inv, Finset.nonempty_iff_ne_empty]

private lemma fiberCond_uniformFinset {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq H] (φ : G →+ H) {A : Finset G} (hA : A.Nonempty) {x : H}
    (hx : (PMF.uniformFinset A hA).map φ x ≠ 0) :
    let Ax := A.filter fun a ↦ φ a = x
    have hx_ne : Ax.Nonempty := (pmf_map_apply_ne_zero_iff φ hA x).1 hx
    (PMF.uniformFinset A hA).fiberCond φ x hx = PMF.uniformFinset Ax hx_ne := by
  intro Ax hx_ne
  ext a
  rw [PMF.fiberCond_apply, PMF.uniformFinset_apply]
  by_cases ha : a ∈ Ax
  · have haA : a ∈ A := (Finset.mem_filter.1 ha).1
    have hφa : φ a = x := (Finset.mem_filter.1 ha).2
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hφa, Set.indicator_of_mem,
      PMF.uniformFinset_apply_of_mem hA haA, Finset.mem_coe, ha]
    rw [pmf_map_apply_eq_filter_card φ hA x,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hx_ne.card_pos.ne'))
        (Or.inl (ENNReal.natCast_ne_top _)),
      inv_inv, mul_left_comm, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hA.card_pos.ne')
        (ENNReal.natCast_ne_top _),
      mul_one]
  · simp only [Finset.mem_coe, ha, not_false_eq_true, Set.indicator_of_notMem]
    by_cases haA : a ∈ A
    · have hφa : φ a ≠ x := fun h ↦ ha (Finset.mem_filter.2 ⟨haA, h⟩)
      simp [Set.mem_preimage, Set.mem_singleton_iff, hφa]
    · simp [PMF.uniformFinset_apply_of_notMem hA haA]

/-- **Homomorphism fiber-selection inequality**: given an additive homomorphism $\phi : G \to+ H$
and nonempty finite subsets $A, B \subseteq G$, there exist nonempty fibers
$A_x = A \cap \phi^{-1}(x)$ and $B_y = B \cap \phi^{-1}(y)$ with relative densities
$\alpha_x = |A_x|/|A|$ and $\beta_y = |B_y|/|B|$ satisfying
$$d_{\mathrm{ent}}(\phi(U_A), \phi(U_B))\,\log\frac{1}{\alpha_x \beta_y}
  \le \bigl(H(\phi(U_A)) + H(\phi(U_B))\bigr)\,
    \bigl(d_{\mathrm{ent}}(U_A, U_B) - d_{\mathrm{ent}}(U_{A_x}, U_{B_y})\bigr).$$ -/
theorem exists_fiber_entropicRuzsaDist_le {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq H] (φ : G →+ H) {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    let uA := PMF.uniformFinset A hA
    let uB := PMF.uniformFinset B hB
    let k := entropicRuzsaDist uA uB
    let kbar := entropicRuzsaDist (uA.map φ) (uB.map φ)
    let M := pmfEntropy (uA.map φ) + pmfEntropy (uB.map φ)
    ∃ (x y : H) (hx : (A.filter fun a ↦ φ a = x).Nonempty)
      (hy : (B.filter fun b ↦ φ b = y).Nonempty),
      let Ax := A.filter fun a ↦ φ a = x
      let By := B.filter fun b ↦ φ b = y
      let α : ℝ := (#Ax : ℝ) / (#A : ℝ)
      let β : ℝ := (#By : ℝ) / (#B : ℝ)
      kbar * Real.log (1 / (α * β)) ≤
        M * (k - entropicRuzsaDist (PMF.uniformFinset Ax hx) (PMF.uniformFinset By hy)) := by
  classical
  intro uA uB k kbar M
  let qA := uA.map φ
  let qB := uB.map φ
  have huA_fin : uA.support.Finite := PMF.finite_support_uniformFinset A hA
  have huB_fin : uB.support.Finite := PMF.finite_support_uniformFinset B hB
  let SA := (huA_fin.image φ).toFinset
  let SB := (huB_fin.image φ).toFinset
  have hSA_supp : qA.support ⊆ (SA : Set H) := by simp [qA, SA, PMF.support_map]
  have hSB_supp : qB.support ⊆ (SB : Set H) := by simp [qB, SB, PMF.support_map]
  have hSA_mem_iff : ∀ x : H, x ∈ SA ↔ (A.filter fun a ↦ φ a = x).Nonempty := fun x ↦ by
    simp only [SA, uA, Set.Finite.mem_toFinset, Set.mem_image, PMF.support_uniformFinset,
      Finset.mem_coe, Finset.Nonempty, Finset.mem_filter]
  have hSB_mem_iff : ∀ y : H, y ∈ SB ↔ (B.filter fun b ↦ φ b = y).Nonempty := fun y ↦ by
    simp only [SB, uB, Set.Finite.mem_toFinset, Set.mem_image, PMF.support_uniformFinset,
      Finset.mem_coe, Finset.Nonempty, Finset.mem_filter]
  have hSA_ne : SA.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    exact ⟨φ a, (hSA_mem_iff (φ a)).2 ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩⟩
  have hSB_ne : SB.Nonempty := by
    obtain ⟨b, hb⟩ := hB
    exact ⟨φ b, (hSB_mem_iff (φ b)).2 ⟨b, Finset.mem_filter.2 ⟨hb, rfl⟩⟩⟩
  have hqA_sum1 : ∑ x ∈ SA, (qA x).toReal = 1 := by
    have h1 : ∑ x ∈ SA, qA x = 1 := by
      rw [← qA.tsum_coe]
      exact (tsum_eq_sum fun x hx ↦ (qA.apply_eq_zero_iff x).2 fun h ↦ hx (hSA_supp h)).symm
    rw [← ENNReal.toReal_sum fun x _ ↦ qA.apply_ne_top x, h1, ENNReal.toReal_one]
  have hqB_sum1 : ∑ y ∈ SB, (qB y).toReal = 1 := by
    have h1 : ∑ y ∈ SB, qB y = 1 := by
      rw [← qB.tsum_coe]
      exact (tsum_eq_sum fun y hy ↦ (qB.apply_eq_zero_iff y).2 fun h ↦ hy (hSB_supp h)).symm
    rw [← ENNReal.toReal_sum fun y _ ↦ qB.apply_ne_top y, h1, ENNReal.toReal_one]
  have hproj := entropicRuzsaDist_addMonoidHom_ge_sum φ huA_fin huB_fin
  change kbar + ∑ x ∈ SA, ∑ y ∈ SB,
      (if hx : qA x ≠ 0 then
        if hy : qB y ≠ 0 then
          (qA x).toReal * (qB y).toReal *
            entropicRuzsaDist (uA.fiberCond φ x hx) (uB.fiberCond φ y hy)
        else 0
      else 0) ≤ k at hproj
  have hsum_dist : ∑ x ∈ SA, ∑ y ∈ SB,
      (qA x).toReal * (qB y).toReal *
        (if hx : (A.filter fun a ↦ φ a = x).Nonempty then
          if hy : (B.filter fun b ↦ φ b = y).Nonempty then
            entropicRuzsaDist (PMF.uniformFinset (A.filter fun a ↦ φ a = x) hx)
              (PMF.uniformFinset (B.filter fun b ↦ φ b = y) hy)
          else 0
        else 0) ≤ k - kbar := by
    have heq : ∑ x ∈ SA, ∑ y ∈ SB,
        (if hx : qA x ≠ 0 then
          if hy : qB y ≠ 0 then
            (qA x).toReal * (qB y).toReal *
              entropicRuzsaDist (uA.fiberCond φ x hx) (uB.fiberCond φ y hy)
          else 0
        else 0) =
        ∑ x ∈ SA, ∑ y ∈ SB,
          (qA x).toReal * (qB y).toReal *
            (if hx : (A.filter fun a ↦ φ a = x).Nonempty then
              if hy : (B.filter fun b ↦ φ b = y).Nonempty then
                entropicRuzsaDist (PMF.uniformFinset (A.filter fun a ↦ φ a = x) hx)
                  (PMF.uniformFinset (B.filter fun b ↦ φ b = y) hy)
              else 0
            else 0) := by
      refine Finset.sum_congr rfl fun x hxSA ↦ Finset.sum_congr rfl fun y hySB ↦ ?_
      have hx_ne' : (A.filter fun a ↦ φ a = x).Nonempty := (hSA_mem_iff x).1 hxSA
      have hy_ne' : (B.filter fun b ↦ φ b = y).Nonempty := (hSB_mem_iff y).1 hySB
      have hx_q : qA x ≠ 0 := (pmf_map_apply_ne_zero_iff φ hA x).2 hx_ne'
      have hy_q : qB y ≠ 0 := (pmf_map_apply_ne_zero_iff φ hB y).2 hy_ne'
      rw [dite_eq_left hx_q, dite_eq_left hy_q, dite_eq_left hx_ne', dite_eq_left hy_ne',
        fiberCond_uniformFinset φ hA hx_q, fiberCond_uniformFinset φ hB hy_q]
    linarith
  have hM_nn : 0 ≤ M := add_nonneg (pmfEntropy_nonneg _) (pmfEntropy_nonneg _)
  have hsum_M_dist : ∑ x ∈ SA, ∑ y ∈ SB,
      (qA x).toReal * (qB y).toReal * (M *
        (if hx : (A.filter fun a ↦ φ a = x).Nonempty then
          if hy : (B.filter fun b ↦ φ b = y).Nonempty then
            entropicRuzsaDist (PMF.uniformFinset (A.filter fun a ↦ φ a = x) hx)
              (PMF.uniformFinset (B.filter fun b ↦ φ b = y) hy)
          else 0
        else 0)) ≤ M * (k - kbar) := by
    have hmul := mul_le_mul_of_nonneg_left hsum_dist hM_nn
    rw [Finset.mul_sum] at hmul
    refine (Finset.sum_congr rfl fun x _ ↦ ?_).symm.trans_le hmul
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hM_eq : ∑ x ∈ SA, ∑ y ∈ SB,
      (qA x).toReal * (qB y).toReal * Real.log (1 / ((qA x).toReal * (qB y).toReal)) = M := by
    have hterm : ∀ x ∈ SA, ∀ y ∈ SB,
        (qA x).toReal * (qB y).toReal * Real.log (1 / ((qA x).toReal * (qB y).toReal)) =
          Real.negMulLog (qA x).toReal * (qB y).toReal +
            (qA x).toReal * Real.negMulLog (qB y).toReal := fun x hxSA y hySB ↦ by
      have hx_q : qA x ≠ 0 :=
        (pmf_map_apply_ne_zero_iff φ hA x).2 ((hSA_mem_iff x).1 hxSA)
      have hy_q : qB y ≠ 0 :=
        (pmf_map_apply_ne_zero_iff φ hB y).2 ((hSB_mem_iff y).1 hySB)
      have hx_pos : 0 < (qA x).toReal := ENNReal.toReal_pos hx_q (qA.apply_ne_top x)
      have hy_pos : 0 < (qB y).toReal := ENNReal.toReal_pos hy_q (qB.apply_ne_top y)
      rw [one_div, Real.log_inv, Real.log_mul hx_pos.ne' hy_pos.ne',
        Real.negMulLog, Real.negMulLog]
      ring
    calc ∑ x ∈ SA, ∑ y ∈ SB,
          (qA x).toReal * (qB y).toReal * Real.log (1 / ((qA x).toReal * (qB y).toReal))
        = ∑ x ∈ SA, ∑ y ∈ SB,
            (Real.negMulLog (qA x).toReal * (qB y).toReal +
              (qA x).toReal * Real.negMulLog (qB y).toReal) :=
          Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ hterm x hx y hy
      _ = (∑ x ∈ SA, ∑ y ∈ SB, Real.negMulLog (qA x).toReal * (qB y).toReal) +
            ∑ x ∈ SA, ∑ y ∈ SB, (qA x).toReal * Real.negMulLog (qB y).toReal := by
          simp_rw [Finset.sum_add_distrib]
      _ = (∑ x ∈ SA, Real.negMulLog (qA x).toReal) * (∑ y ∈ SB, (qB y).toReal) +
            (∑ x ∈ SA, (qA x).toReal) * (∑ y ∈ SB, Real.negMulLog (qB y).toReal) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = M := by
          rw [← pmfEntropy_eq_sum_finset hSA_supp, ← pmfEntropy_eq_sum_finset hSB_supp,
            hqA_sum1, hqB_sum1, mul_one, one_mul]
  have hsum_kbar_M : ∑ x ∈ SA, ∑ y ∈ SB,
      (qA x).toReal * (qB y).toReal * (kbar * Real.log (1 / ((qA x).toReal * (qB y).toReal))) =
      kbar * M := by
    calc ∑ x ∈ SA, ∑ y ∈ SB,
          (qA x).toReal * (qB y).toReal *
            (kbar * Real.log (1 / ((qA x).toReal * (qB y).toReal)))
        = ∑ x ∈ SA, ∑ y ∈ SB,
            kbar * ((qA x).toReal * (qB y).toReal *
              Real.log (1 / ((qA x).toReal * (qB y).toReal))) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = kbar * M := by simp_rw [← Finset.mul_sum, hM_eq]
  have hsum_total : ∑ x ∈ SA, ∑ y ∈ SB,
      (qA x).toReal * (qB y).toReal *
        (M * (if hx : (A.filter fun a ↦ φ a = x).Nonempty then
                if hy : (B.filter fun b ↦ φ b = y).Nonempty then
                  entropicRuzsaDist (PMF.uniformFinset (A.filter fun a ↦ φ a = x) hx)
                    (PMF.uniformFinset (B.filter fun b ↦ φ b = y) hy)
                else 0
              else 0) +
          kbar * Real.log (1 / ((qA x).toReal * (qB y).toReal))) ≤ M * k := by
    have hadd : ∑ x ∈ SA, ∑ y ∈ SB,
        (qA x).toReal * (qB y).toReal *
          (M * (if hx : (A.filter fun a ↦ φ a = x).Nonempty then
                  if hy : (B.filter fun b ↦ φ b = y).Nonempty then
                    entropicRuzsaDist (PMF.uniformFinset (A.filter fun a ↦ φ a = x) hx)
                      (PMF.uniformFinset (B.filter fun b ↦ φ b = y) hy)
                  else 0
                else 0) +
            kbar * Real.log (1 / ((qA x).toReal * (qB y).toReal))) =
        (∑ x ∈ SA, ∑ y ∈ SB,
          (qA x).toReal * (qB y).toReal *
            (M * (if hx : (A.filter fun a ↦ φ a = x).Nonempty then
                    if hy : (B.filter fun b ↦ φ b = y).Nonempty then
                      entropicRuzsaDist (PMF.uniformFinset (A.filter fun a ↦ φ a = x) hx)
                        (PMF.uniformFinset (B.filter fun b ↦ φ b = y) hy)
                    else 0
                  else 0))) +
          ∑ x ∈ SA, ∑ y ∈ SB,
            (qA x).toReal * (qB y).toReal *
              (kbar * Real.log (1 / ((qA x).toReal * (qB y).toReal))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hadd, hsum_kbar_M]
    linarith
  have hsum_w : ∑ x ∈ SA, ∑ y ∈ SB, (qA x).toReal * (qB y).toReal * (M * k) = M * k := by
    calc ∑ x ∈ SA, ∑ y ∈ SB, (qA x).toReal * (qB y).toReal * (M * k)
        = (∑ x ∈ SA, ∑ y ∈ SB, (qA x).toReal * (qB y).toReal) * (M * k) := by
          simp_rw [← Finset.sum_mul]
      _ = (∑ x ∈ SA, (qA x).toReal * ∑ y ∈ SB, (qB y).toReal) * (M * k) := by
          simp_rw [← Finset.mul_sum]
      _ = (∑ x ∈ SA, (qA x).toReal) * (∑ y ∈ SB, (qB y).toReal) * (M * k) := by
          rw [← Finset.sum_mul]
      _ = M * k := by rw [hqA_sum1, hqB_sum1, mul_one, one_mul]
  by_contra hnone
  push Not at hnone
  have hstrict : ∑ xy ∈ SA ×ˢ SB, (qA xy.1).toReal * (qB xy.2).toReal * (M * k) <
      ∑ xy ∈ SA ×ˢ SB, (qA xy.1).toReal * (qB xy.2).toReal *
        (M * (if hx : (A.filter fun a ↦ φ a = xy.1).Nonempty then
                if hy : (B.filter fun b ↦ φ b = xy.2).Nonempty then
                  entropicRuzsaDist (PMF.uniformFinset (A.filter fun a ↦ φ a = xy.1) hx)
                    (PMF.uniformFinset (B.filter fun b ↦ φ b = xy.2) hy)
                else 0
              else 0) +
          kbar * Real.log (1 / ((qA xy.1).toReal * (qB xy.2).toReal))) := by
    refine Finset.sum_lt_sum_of_nonempty (hSA_ne.product hSB_ne) fun ⟨x, y⟩ hxy ↦ ?_
    rcases Finset.mem_product.1 hxy with ⟨hxSA, hySB⟩
    have hx_ne' : (A.filter fun a ↦ φ a = x).Nonempty := (hSA_mem_iff x).1 hxSA
    have hy_ne' : (B.filter fun b ↦ φ b = y).Nonempty := (hSB_mem_iff y).1 hySB
    have hx_q : qA x ≠ 0 := (pmf_map_apply_ne_zero_iff φ hA x).2 hx_ne'
    have hy_q : qB y ≠ 0 := (pmf_map_apply_ne_zero_iff φ hB y).2 hy_ne'
    have hw_pos : 0 < (qA x).toReal * (qB y).toReal :=
      mul_pos (ENNReal.toReal_pos hx_q (qA.apply_ne_top x))
        (ENNReal.toReal_pos hy_q (qB.apply_ne_top y))
    have hxy_lt := hnone x y hx_ne' hy_ne'
    dsimp only at hxy_lt
    have hqA_eq : (qA x).toReal = (#(A.filter fun a ↦ φ a = x) : ℝ) / (#A : ℝ) := by
      dsimp only [qA]
      rw [pmf_map_apply_eq_filter_card φ hA x, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
    have hqB_eq : (qB y).toReal = (#(B.filter fun b ↦ φ b = y) : ℝ) / (#B : ℝ) := by
      dsimp only [qB]
      rw [pmf_map_apply_eq_filter_card φ hB y, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]
    rw [dite_eq_left hx_ne', dite_eq_left hy_ne']
    rw [← hqA_eq, ← hqB_eq] at hxy_lt
    exact mul_lt_mul_of_pos_left (by linarith) hw_pos
  rw [Finset.sum_product, Finset.sum_product, hsum_w] at hstrict
  linarith

end HomomorphismFiberSelection

section LatticeAndPureHelpers

private lemma pmf_eq_pure_of_pmfEntropy_eq_zero {α : Type*} {p : PMF α}
    (hp : p.support.Finite) (h0 : pmfEntropy p = 0) :
    ∃ a : α, p = PMF.pure a := by
  classical
  obtain ⟨a, _, ha_le⟩ := exists_exp_neg_pmfEntropy_le hp
  rw [h0, neg_zero, Real.exp_zero] at ha_le
  have ha_le1 : (p a).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one a)
  have ha_one : p a = 1 := (ENNReal.toReal_eq_one_iff (p a)).1 (le_antisymm ha_le1 ha_le)
  refine ⟨a, ?_⟩
  ext x
  by_cases hx : x = a
  · subst hx; simp [ha_one]
  · have hle : p x + p a ≤ 1 := by
      rw [← p.tsum_coe, ← Finset.sum_pair hx]
      exact sum_le_tsum ({x, a} : Finset α)
    rw [ha_one] at hle
    have hx0 : p x = 0 :=
      le_antisymm ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 (by simpa using hle))
        bot_le
    simp [hx0, PMF.pure_apply, hx]

/-- Pushforward of a uniform finset distribution by an injective map is uniform on the image. -/
theorem uniformFinset_map_injective {α β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {S : Finset α} (hS : S.Nonempty) :
    (PMF.uniformFinset S hS).map f = PMF.uniformFinset (S.image f) (hS.image f) := by
  ext b
  by_cases hb : b ∈ S.image f
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    rw [PMF.map_apply, tsum_eq_single a fun x hx ↦ by
        simp [show f a ≠ f x from fun h ↦ hx (hf h.symm)],
      ite_eq_left rfl, PMF.uniformFinset_apply_of_mem hS ha,
      PMF.uniformFinset_apply_of_mem (hS.image f) hb,
      Finset.card_image_of_injective S hf]
  · have hzero : ((PMF.uniformFinset S hS).map f) b = 0 := by
      rw [PMF.apply_eq_zero_iff, PMF.support_map, PMF.support_uniformFinset]
      rintro ⟨a, ha, rfl⟩
      exact hb (Finset.mem_image_of_mem f ha)
    rw [hzero, PMF.uniformFinset_apply_of_notMem (hS.image f) hb]

private lemma entropicRuzsaDist_map_addMonoidHom_of_injective {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] {ι : G →+ H} (hι : Function.Injective ι)
    (p q : PMF G) :
    entropicRuzsaDist (p.map ι) (q.map ι) = entropicRuzsaDist p q := by
  rw [entropicRuzsaDist_def, entropicRuzsaDist_def,
    ← PMF.map_subConv_hom (fun x y ↦ map_sub ι x y),
    pmfEntropy_map_of_injOn hι.injOn, pmfEntropy_map_of_injOn hι.injOn,
    pmfEntropy_map_of_injOn hι.injOn]

/-- **Lattice reduction to spanning difference sets**: any nonempty finite `A, B ⊆ ℤ^D` admit
translates `A₁, B₁ ⊆ ℤ^{D'}` embedded via an injective additive homomorphism `ι` with
preserving cardinalities, `d_ent(U_{A₁}, U_{B₁}) = d_ent(U_A, U_B)`, and
`span_ℤ((A₁ - A₁) ∪ (B₁ - B₁)) = ⊤`. -/
theorem exists_lattice_reduction {D : ℕ}
    {A B : Finset (Fin D → ℤ)} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ (D' : ℕ) (A₁ B₁ : Finset (Fin D' → ℤ)) (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty)
      (ι : (Fin D' → ℤ) →+ (Fin D → ℤ)) (a₀ b₀ : Fin D → ℤ),
      Function.Injective ι ∧
      #A₁ = #A ∧ #B₁ = #B ∧
      A₁.image ι = (-a₀) +ᵥ A ∧
      B₁.image ι = (-b₀) +ᵥ B ∧
      Submodule.span ℤ ((((A₁ - A₁ : Finset (Fin D' → ℤ)) : Set (Fin D' → ℤ)) ∪
        ((B₁ - B₁ : Finset (Fin D' → ℤ)) : Set (Fin D' → ℤ)))) = ⊤ ∧
      entropicRuzsaDist (PMF.uniformFinset A₁ hA₁) (PMF.uniformFinset B₁ hB₁) =
        entropicRuzsaDist (PMF.uniformFinset A hA) (PMF.uniformFinset B hB) := by
  classical
  have ⟨a₀, ha₀⟩ := hA
  have ⟨b₀, hb₀⟩ := hB
  let S : Submodule ℤ (Fin D → ℤ) :=
    Submodule.span ℤ ((((A - A : Finset (Fin D → ℤ)) : Set (Fin D → ℤ)) ∪
      ((B - B : Finset (Fin D → ℤ)) : Set (Fin D → ℤ))))
  obtain ⟨D', bS⟩ := S.basisOfPid (Pi.basisFun ℤ (Fin D))
  let e : S ≃ₗ[ℤ] (Fin D' → ℤ) := bS.equivFun
  let ι : (Fin D' → ℤ) →+ (Fin D → ℤ) := S.subtype.toAddMonoidHom.comp e.symm.toAddMonoidHom
  have hι_inj : Function.Injective ι :=
    Subtype.val_injective.comp e.symm.injective
  let fA : {a : Fin D → ℤ // a ∈ A} → (Fin D' → ℤ) := fun a ↦
    e ⟨a.1 - a₀, Submodule.subset_span (Or.inl (Finset.mem_coe.2 (Finset.sub_mem_sub a.2 ha₀)))⟩
  let fB : {b : Fin D → ℤ // b ∈ B} → (Fin D' → ℤ) := fun b ↦
    e ⟨b.1 - b₀, Submodule.subset_span (Or.inr (Finset.mem_coe.2 (Finset.sub_mem_sub b.2 hb₀)))⟩
  have hfA_inj : Function.Injective fA := fun a₁ a₂ h ↦ by
    have heq := congrArg Subtype.val (e.injective h)
    exact Subtype.ext (sub_left_injective heq)
  have hfB_inj : Function.Injective fB := fun b₁ b₂ h ↦ by
    have heq := congrArg Subtype.val (e.injective h)
    exact Subtype.ext (sub_left_injective heq)
  let A₁ : Finset (Fin D' → ℤ) := A.attach.image fA
  let B₁ : Finset (Fin D' → ℤ) := B.attach.image fB
  have hA₁ : A₁.Nonempty := ⟨fA ⟨a₀, ha₀⟩, Finset.mem_image_of_mem fA (Finset.mem_attach A _)⟩
  have hB₁ : B₁.Nonempty := ⟨fB ⟨b₀, hb₀⟩, Finset.mem_image_of_mem fB (Finset.mem_attach B _)⟩
  have hA₁_card : #A₁ = #A :=
    (Finset.card_image_of_injective A.attach hfA_inj).trans A.card_attach
  have hB₁_card : #B₁ = #B :=
    (Finset.card_image_of_injective B.attach hfB_inj).trans B.card_attach
  have hι_fA : ∀ a : {a : Fin D → ℤ // a ∈ A}, ι (fA a) = a.1 - a₀ := fun a ↦ by
    dsimp only [ι, fA]
    simp [LinearEquiv.symm_apply_apply]
  have hι_fB : ∀ b : {b : Fin D → ℤ // b ∈ B}, ι (fB b) = b.1 - b₀ := fun b ↦ by
    dsimp only [ι, fB]
    simp [LinearEquiv.symm_apply_apply]
  have hA₁_img : A₁.image ι = (-a₀) +ᵥ A := by
    ext z
    simp only [A₁, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_vadd_finset, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, by rw [hι_fA ⟨a, ha⟩]; abel⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨fA ⟨a, ha⟩, ⟨a, ha, rfl⟩, by rw [hι_fA ⟨a, ha⟩]; abel⟩
  have hB₁_img : B₁.image ι = (-b₀) +ᵥ B := by
    ext z
    simp only [B₁, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_vadd_finset, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, by rw [hι_fB ⟨b, hb⟩]; abel⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨fB ⟨b, hb⟩, ⟨b, hb, rfl⟩, by rw [hι_fB ⟨b, hb⟩]; abel⟩
  let T : Submodule ℤ (Fin D' → ℤ) :=
    Submodule.span ℤ ((((A₁ - A₁ : Finset (Fin D' → ℤ)) : Set (Fin D' → ℤ)) ∪
      ((B₁ - B₁ : Finset (Fin D' → ℤ)) : Set (Fin D' → ℤ))))
  have hS_to_T : ∀ (x : Fin D → ℤ) (hx : x ∈ S), e ⟨x, hx⟩ ∈ T := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      rcases hu with huA | huB
      · obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Finset.mem_sub.1 (Finset.mem_coe.1 huA)
        have ha₁S : a₁ - a₀ ∈ S :=
          Submodule.subset_span (Or.inl (Finset.mem_coe.2 (Finset.sub_mem_sub ha₁ ha₀)))
        have ha₂S : a₂ - a₀ ∈ S :=
          Submodule.subset_span (Or.inl (Finset.mem_coe.2 (Finset.sub_mem_sub ha₂ ha₀)))
        have hsub : (⟨a₁ - a₂, Submodule.subset_span (Or.inl huA)⟩ : S) =
            ⟨a₁ - a₀, ha₁S⟩ - ⟨a₂ - a₀, ha₂S⟩ := by
          ext i; dsimp; abel
        rw [hsub, map_sub]
        exact Submodule.subset_span (Or.inl (Finset.mem_coe.2 (Finset.sub_mem_sub
          (Finset.mem_image_of_mem fA (Finset.mem_attach A ⟨a₁, ha₁⟩))
          (Finset.mem_image_of_mem fA (Finset.mem_attach A ⟨a₂, ha₂⟩)))))
      · obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_sub.1 (Finset.mem_coe.1 huB)
        have hb₁S : b₁ - b₀ ∈ S :=
          Submodule.subset_span (Or.inr (Finset.mem_coe.2 (Finset.sub_mem_sub hb₁ hb₀)))
        have hb₂S : b₂ - b₀ ∈ S :=
          Submodule.subset_span (Or.inr (Finset.mem_coe.2 (Finset.sub_mem_sub hb₂ hb₀)))
        have hsub : (⟨b₁ - b₂, Submodule.subset_span (Or.inr huB)⟩ : S) =
            ⟨b₁ - b₀, hb₁S⟩ - ⟨b₂ - b₀, hb₂S⟩ := by
          ext i; dsimp; abel
        rw [hsub, map_sub]
        exact Submodule.subset_span (Or.inr (Finset.mem_coe.2 (Finset.sub_mem_sub
          (Finset.mem_image_of_mem fB (Finset.mem_attach B ⟨b₁, hb₁⟩))
          (Finset.mem_image_of_mem fB (Finset.mem_attach B ⟨b₂, hb₂⟩)))))
    | zero =>
      have h0 : (⟨0, S.zero_mem⟩ : S) = 0 := rfl
      rw [h0, map_zero]
      exact T.zero_mem
    | add x y hx hy ihx ihy =>
      have hxy : (⟨x + y, S.add_mem hx hy⟩ : S) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [hxy, map_add]
      exact T.add_mem ihx ihy
    | smul c x hx ihx =>
      have hcx : (⟨c • x, S.smul_mem c hx⟩ : S) = c • ⟨x, hx⟩ := rfl
      rw [hcx, map_smul]
      exact T.smul_mem c ihx
  have hT_top : T = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    have hv := hS_to_T (e.symm v).1 (e.symm v).2
    have hv_eq : e ⟨(e.symm v).1, (e.symm v).2⟩ = v := e.apply_symm_apply v
    rwa [hv_eq] at hv
  have hdist_eq : entropicRuzsaDist (PMF.uniformFinset A₁ hA₁) (PMF.uniformFinset B₁ hB₁) =
      entropicRuzsaDist (PMF.uniformFinset A hA) (PMF.uniformFinset B hB) := by
    have hA_vadd : (-a₀) +ᵥ A = A.image (· + (-a₀)) := by
      ext z
      simp only [Finset.mem_vadd_finset, Finset.mem_image, vadd_eq_add]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by rw [← h]; abel⟩,
        fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by rw [← h]; abel⟩⟩
    have hB_vadd : (-b₀) +ᵥ B = B.image (· + (-b₀)) := by
      ext z
      simp only [Finset.mem_vadd_finset, Finset.mem_image, vadd_eq_add]
      exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, hb, by rw [← h]; abel⟩,
        fun ⟨b, hb, h⟩ ↦ ⟨b, hb, by rw [← h]; abel⟩⟩
    have hA_map : (PMF.uniformFinset A₁ hA₁).map ι =
        (PMF.uniformFinset A hA).map (· + (-a₀)) := by
      rw [uniformFinset_map_injective hι_inj hA₁,
        uniformFinset_map_injective (add_left_injective (-a₀)) hA]
      simp_rw [hA₁_img, hA_vadd]
    have hB_map : (PMF.uniformFinset B₁ hB₁).map ι =
        (PMF.uniformFinset B hB).map (· + (-b₀)) := by
      rw [uniformFinset_map_injective hι_inj hB₁,
        uniformFinset_map_injective (add_left_injective (-b₀)) hB]
      simp_rw [hB₁_img, hB_vadd]
    rw [← entropicRuzsaDist_map_addMonoidHom_of_injective hι_inj, hA_map, hB_map,
      entropicRuzsaDist_map_add_right]
  exact ⟨D', A₁, B₁, hA₁, hB₁, ι, a₀, b₀, hι_inj, hA₁_card, hB₁_card,
    hA₁_img, hB₁_img, hT_top, hdist_eq⟩

private lemma not_forall_eq_of_span_top {D : ℕ} {H : Type*} [AddCommGroup H]
    {A B : Finset (Fin D → ℤ)}
    (hspan : Submodule.span ℤ ((((A - A : Finset (Fin D → ℤ)) : Set (Fin D → ℤ)) ∪
      ((B - B : Finset (Fin D → ℤ)) : Set (Fin D → ℤ)))) = ⊤)
    (ψ : (Fin D → ℤ) →+ H) (hψ : ∃ v : Fin D → ℤ, ψ v ≠ 0) (x y : H) :
    ¬ ((∀ a ∈ A, ψ a = x) ∧ (∀ b ∈ B, ψ b = y)) := by
  rintro ⟨hA_eq, hB_eq⟩
  let K : Submodule ℤ (Fin D → ℤ) :=
    { carrier := {z | ψ z = 0}
      zero_mem' := map_zero ψ
      add_mem' := fun ha hb ↦ by change ψ (_ + _) = 0; rw [map_add, ha, hb, add_zero]
      smul_mem' := fun c z hz ↦ by
        change ψ (c • z) = 0
        rw [map_zsmul, hz, smul_zero] }
  have hle : Submodule.span ℤ ((((A - A : Finset (Fin D → ℤ)) : Set (Fin D → ℤ)) ∪
      ((B - B : Finset (Fin D → ℤ)) : Set (Fin D → ℤ)))) ≤ K := by
    rw [Submodule.span_le]
    rintro z (hz | hz)
    · obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Finset.mem_sub.1 (Finset.mem_coe.1 hz)
      change ψ (a₁ - a₂) = 0
      rw [map_sub, hA_eq a₁ ha₁, hA_eq a₂ ha₂, sub_self]
    · obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_sub.1 (Finset.mem_coe.1 hz)
      change ψ (b₁ - b₂) = 0
      rw [map_sub, hB_eq b₁ hb₁, hB_eq b₂ hb₂, sub_self]
  rw [hspan, top_le_iff] at hle
  obtain ⟨v, hv⟩ := hψ
  have hvK : v ∈ K := hle ▸ Submodule.mem_top
  exact hv hvK

private lemma card_filter_lt_of_span_top {D : ℕ} {H : Type*} [AddCommGroup H] [DecidableEq H]
    {A B : Finset (Fin D → ℤ)}
    (hspan : Submodule.span ℤ ((((A - A : Finset (Fin D → ℤ)) : Set (Fin D → ℤ)) ∪
      ((B - B : Finset (Fin D → ℤ)) : Set (Fin D → ℤ)))) = ⊤)
    (ψ : (Fin D → ℤ) →+ H) (hψ : ∃ v : Fin D → ℤ, ψ v ≠ 0) (x y : H) :
    #(A.filter fun a ↦ ψ a = x) + #(B.filter fun b ↦ ψ b = y) < #A + #B := by
  have hA_le : #(A.filter fun a ↦ ψ a = x) ≤ #A := Finset.card_filter_le A _
  have hB_le : #(B.filter fun b ↦ ψ b = y) ≤ #B := Finset.card_filter_le B _
  by_contra hge
  have hA_eq_card : #(A.filter fun a ↦ ψ a = x) = #A := by omega
  have hB_eq_card : #(B.filter fun b ↦ ψ b = y) = #B := by omega
  have hA_eq : A.filter (fun a ↦ ψ a = x) = A :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hA_eq_card.ge
  have hB_eq : B.filter (fun b ↦ ψ b = y) = B :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hB_eq_card.ge
  refine not_forall_eq_of_span_top hspan ψ hψ x y ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [← hA_eq] at ha
    exact (Finset.mem_filter.1 ha).2
  · rw [← hB_eq] at hb
    exact (Finset.mem_filter.1 hb).2

/-- If `(A - A) ∪ (B - B)` spans `ℤ^D` and `ψ` is nontrivial, then `H(ψ(U_A)) + H(ψ(U_B)) > 0`. -/
theorem add_pmfEntropy_map_pos_of_span_top {D : ℕ} {H : Type*} [AddCommGroup H]
    {A B : Finset (Fin D → ℤ)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hspan : Submodule.span ℤ ((((A - A : Finset (Fin D → ℤ)) : Set (Fin D → ℤ)) ∪
      ((B - B : Finset (Fin D → ℤ)) : Set (Fin D → ℤ)))) = ⊤)
    (ψ : (Fin D → ℤ) →+ H) (hψ : ∃ v : Fin D → ℤ, ψ v ≠ 0) :
    0 < pmfEntropy ((PMF.uniformFinset A hA).map ψ) +
      pmfEntropy ((PMF.uniformFinset B hB).map ψ) := by
  by_contra hle
  push Not at hle
  have h1 : pmfEntropy ((PMF.uniformFinset A hA).map ψ) = 0 :=
    le_antisymm (by linarith [pmfEntropy_nonneg ((PMF.uniformFinset B hB).map ψ)])
      (pmfEntropy_nonneg _)
  have h2 : pmfEntropy ((PMF.uniformFinset B hB).map ψ) = 0 :=
    le_antisymm (by linarith [pmfEntropy_nonneg ((PMF.uniformFinset A hA).map ψ)])
      (pmfEntropy_nonneg _)
  have hA_fin : ((PMF.uniformFinset A hA).map ψ).support.Finite := by
    rw [PMF.support_map]
    exact (PMF.finite_support_uniformFinset A hA).image ψ
  have hB_fin : ((PMF.uniformFinset B hB).map ψ).support.Finite := by
    rw [PMF.support_map]
    exact (PMF.finite_support_uniformFinset B hB).image ψ
  obtain ⟨x, hx⟩ := pmf_eq_pure_of_pmfEntropy_eq_zero hA_fin h1
  obtain ⟨y, hy⟩ := pmf_eq_pure_of_pmfEntropy_eq_zero hB_fin h2
  refine not_forall_eq_of_span_top hspan ψ hψ x y ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have hmem : ψ a ∈ ((PMF.uniformFinset A hA).map ψ).support :=
      (PMF.mem_support_map_iff ψ (PMF.uniformFinset A hA) (ψ a)).2
        ⟨a, by simp [PMF.support_uniformFinset, ha], rfl⟩
    rw [hx, PMF.support_pure, Set.mem_singleton_iff] at hmem
    exact hmem
  · have hmem : ψ b ∈ ((PMF.uniformFinset B hB).map ψ).support :=
      (PMF.mem_support_map_iff ψ (PMF.uniformFinset B hB) (ψ b)).2
        ⟨b, by simp [PMF.support_uniformFinset, hb], rfl⟩
    rw [hy, PMF.support_pure, Set.mem_singleton_iff] at hmem
    exact hmem

end LatticeAndPureHelpers

section FiberAndSmallSumsetSteps

/-- **Manners fiber descent step**: given a nontrivial homomorphism `ψ : ℤ^{D'} →+ H` satisfying
`H(ψ(U_{A₁})) + H(ψ(U_{B₁})) ≤ Bfac * d_ent(ψ(U_{A₁}), ψ(U_{B₁})) > 0`, selects nonempty
fibers `Ax ⊆ A₁` and `By ⊆ B₁` with `#Ax + #By < #A₁ + #B₁`, `k' ≤ k`, and
`log (#A₁ / #Ax) + log (#B₁ / #By) ≤ Bfac * (k - k')`. -/
theorem manners_fiber_step {D' : ℕ} {H : Type*} [AddCommGroup H]
    {A₁ B₁ : Finset (Fin D' → ℤ)} (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty)
    (hspan : Submodule.span ℤ ((((A₁ - A₁ : Finset (Fin D' → ℤ)) : Set (Fin D' → ℤ)) ∪
      ((B₁ - B₁ : Finset (Fin D' → ℤ)) : Set (Fin D' → ℤ)))) = ⊤)
    (ψ : (Fin D' → ℤ) →+ H) (hψ_nontriv : ∃ v : Fin D' → ℤ, ψ v ≠ 0) {Bfac : ℝ}
    (hkbar_pos : 0 < entropicRuzsaDist ((PMF.uniformFinset A₁ hA₁).map ψ)
      ((PMF.uniformFinset B₁ hB₁).map ψ))
    (hM_le : pmfEntropy ((PMF.uniformFinset A₁ hA₁).map ψ) +
      pmfEntropy ((PMF.uniformFinset B₁ hB₁).map ψ) ≤
      Bfac * entropicRuzsaDist ((PMF.uniformFinset A₁ hA₁).map ψ)
        ((PMF.uniformFinset B₁ hB₁).map ψ)) :
    ∃ (Ax By : Finset (Fin D' → ℤ)) (hx : Ax.Nonempty) (hy : By.Nonempty),
      Ax ⊆ A₁ ∧ By ⊆ B₁ ∧ #Ax + #By < #A₁ + #B₁ ∧
      let k := entropicRuzsaDist (PMF.uniformFinset A₁ hA₁) (PMF.uniformFinset B₁ hB₁)
      let k' := entropicRuzsaDist (PMF.uniformFinset Ax hx) (PMF.uniformFinset By hy)
      k' ≤ k ∧ Real.log ((#A₁ : ℝ) / (#Ax : ℝ)) + Real.log ((#B₁ : ℝ) / (#By : ℝ)) ≤
        Bfac * (k - k') := by
  classical
  obtain ⟨x, y, hx, hy, hfiber⟩ := exists_fiber_entropicRuzsaDist_le ψ hA₁ hB₁
  dsimp only at hfiber
  let Ax := A₁.filter fun a ↦ ψ a = x
  let By := B₁.filter fun b ↦ ψ b = y
  let k := entropicRuzsaDist (PMF.uniformFinset A₁ hA₁) (PMF.uniformFinset B₁ hB₁)
  let kbar := entropicRuzsaDist ((PMF.uniformFinset A₁ hA₁).map ψ)
    ((PMF.uniformFinset B₁ hB₁).map ψ)
  let k' := entropicRuzsaDist (PMF.uniformFinset Ax hx) (PMF.uniformFinset By hy)
  have hAx_pos : (0 : ℝ) < #Ax := Nat.cast_pos.mpr hx.card_pos
  have hBy_pos : (0 : ℝ) < #By := Nat.cast_pos.mpr hy.card_pos
  have hA₁_pos : (0 : ℝ) < #A₁ := Nat.cast_pos.mpr hA₁.card_pos
  have hB₁_pos : (0 : ℝ) < #B₁ := Nat.cast_pos.mpr hB₁.card_pos
  have hα_pos : 0 < (#Ax : ℝ) / (#A₁ : ℝ) := div_pos hAx_pos hA₁_pos
  have hβ_pos : 0 < (#By : ℝ) / (#B₁ : ℝ) := div_pos hBy_pos hB₁_pos
  have hα_le1 : (#Ax : ℝ) / (#A₁ : ℝ) ≤ 1 :=
    (div_le_one hA₁_pos).2 (Nat.cast_le.mpr (Finset.card_filter_le _ _))
  have hβ_le1 : (#By : ℝ) / (#B₁ : ℝ) ≤ 1 :=
    (div_le_one hB₁_pos).2 (Nat.cast_le.mpr (Finset.card_filter_le _ _))
  have hmul_le1 : ((#Ax : ℝ) / (#A₁ : ℝ)) * ((#By : ℝ) / (#B₁ : ℝ)) ≤ 1 := by
    calc ((#Ax : ℝ) / (#A₁ : ℝ)) * ((#By : ℝ) / (#B₁ : ℝ))
        ≤ 1 * ((#By : ℝ) / (#B₁ : ℝ)) := mul_le_mul_of_nonneg_right hα_le1 hβ_pos.le
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hβ_le1 zero_le_one
      _ = 1 := one_mul 1
  have hinv_le : 1 ≤ 1 / (((#Ax : ℝ) / (#A₁ : ℝ)) * ((#By : ℝ) / (#B₁ : ℝ))) :=
    (one_le_div (mul_pos hα_pos hβ_pos)).2 hmul_le1
  have hlog_eq : Real.log (1 / (((#Ax : ℝ) / (#A₁ : ℝ)) * ((#By : ℝ) / (#B₁ : ℝ)))) =
      Real.log ((#A₁ : ℝ) / (#Ax : ℝ)) + Real.log ((#B₁ : ℝ) / (#By : ℝ)) := by
    rw [one_div, mul_inv, inv_div, inv_div,
      Real.log_mul (div_pos hA₁_pos hAx_pos).ne' (div_pos hB₁_pos hBy_pos).ne']
  have hlog_nn : 0 ≤ Real.log (1 / (((#Ax : ℝ) / (#A₁ : ℝ)) * ((#By : ℝ) / (#B₁ : ℝ)))) :=
    Real.log_nonneg hinv_le
  have hM_pos : 0 < pmfEntropy ((PMF.uniformFinset A₁ hA₁).map ψ) +
      pmfEntropy ((PMF.uniformFinset B₁ hB₁).map ψ) :=
    add_pmfEntropy_map_pos_of_span_top hA₁ hB₁ hspan ψ hψ_nontriv
  have hk'_le_k : k' ≤ k := by
    have hlhs_nn : 0 ≤ kbar * Real.log (1 / (((#Ax : ℝ) / (#A₁ : ℝ)) * ((#By : ℝ) / (#B₁ : ℝ)))) :=
      mul_nonneg hkbar_pos.le hlog_nn
    change kbar * Real.log (1 / (((#Ax : ℝ) / (#A₁ : ℝ)) * ((#By : ℝ) / (#B₁ : ℝ)))) ≤
      (pmfEntropy ((PMF.uniformFinset A₁ hA₁).map ψ) +
        pmfEntropy ((PMF.uniformFinset B₁ hB₁).map ψ)) * (k - k') at hfiber
    nlinarith
  have hdiff_nn : 0 ≤ k - k' := sub_nonneg.mpr hk'_le_k
  have hlog_step : Real.log ((#A₁ : ℝ) / (#Ax : ℝ)) + Real.log ((#B₁ : ℝ) / (#By : ℝ)) ≤
      Bfac * (k - k') := by
    have hmul : kbar * (Real.log ((#A₁ : ℝ) / (#Ax : ℝ)) + Real.log ((#B₁ : ℝ) / (#By : ℝ))) ≤
        kbar * (Bfac * (k - k')) := by
      rw [← hlog_eq]
      calc kbar * Real.log (1 / (((#Ax : ℝ) / (#A₁ : ℝ)) * ((#By : ℝ) / (#B₁ : ℝ))))
          ≤ (pmfEntropy ((PMF.uniformFinset A₁ hA₁).map ψ) +
              pmfEntropy ((PMF.uniformFinset B₁ hB₁).map ψ)) * (k - k') := hfiber
        _ ≤ (Bfac * kbar) * (k - k') := mul_le_mul_of_nonneg_right hM_le hdiff_nn
        _ = kbar * (Bfac * (k - k')) := by ring
    exact le_of_mul_le_mul_left hmul hkbar_pos
  have hcard_lt : #Ax + #By < #A₁ + #B₁ :=
    card_filter_lt_of_span_top hspan ψ hψ_nontriv x y
  exact ⟨Ax, By, hx, hy, Finset.filter_subset _ _, Finset.filter_subset _ _, hcard_lt,
    hk'_le_k, hlog_step⟩


/-- Every nonempty finite `A ⊆ ℤ^D` satisfies `2 * #A - 1 ≤ #(A + A)`. -/
theorem two_mul_card_sub_one_le_card_add_int {D : ℕ} {A : Finset (Fin D → ℤ)}
    (hA : A.Nonempty) : 2 * #A - 1 ≤ #(A + A) := by
  classical
  let B : Finset (Lex (Fin D → ℤ)) := A.image toLex
  have hB : B.Nonempty := hA.image toLex
  have hB_card : #B = #A := Finset.card_image_of_injective A toLex.injective
  have hBB_card : #(B + B) = #(A + A) := by
    have hEq : B + B = (A + A).image toLex := by
      ext z
      simp only [B, Finset.mem_add, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨toLex a, ⟨a, ha, rfl⟩, toLex b, ⟨b, hb, rfl⟩, rfl⟩
    rw [hEq, Finset.card_image_of_injective (A + A) toLex.injective]
  let m : Lex (Fin D → ℤ) := B.min' hB
  let M : Lex (Fin D → ℤ) := B.max' hB
  let S₁ : Finset (Lex (Fin D → ℤ)) := B.image (m + ·)
  let S₂ : Finset (Lex (Fin D → ℤ)) := B.image (· + M)
  have hS₁_card : #S₁ = #B := Finset.card_image_of_injective B (add_right_injective m)
  have hS₂_card : #S₂ = #B := Finset.card_image_of_injective B (add_left_injective M)
  have hunion_sub : S₁ ∪ S₂ ⊆ B + B := Finset.union_subset
    (fun z hz ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.add_mem_add (Finset.min'_mem B hB) hx)
    (fun z hz ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.add_mem_add hy (Finset.max'_mem B hB))
  have hinter_sub : S₁ ∩ S₂ ⊆ {m + M} := by
    intro z hz
    rw [Finset.mem_inter] at hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz.1
    obtain ⟨y, hy, hyM⟩ := Finset.mem_image.mp hz.2
    have hyx : y + x = m + x := le_antisymm
      ((add_le_add_right (Finset.le_max' B x hx) y).trans_eq hyM)
      (add_le_add_left (Finset.min'_le B y hy) x)
    simp [add_left_cancel (hyx.trans hyM.symm)]
  have hcard_inter : #(S₁ ∩ S₂) ≤ 1 := (Finset.card_le_card hinter_sub).trans (by simp)
  have hsum : #S₁ + #S₂ = #(S₁ ∪ S₂) + #(S₁ ∩ S₂) :=
    (Finset.card_union_add_card_inter S₁ S₂).symm
  have hunion_le : #(S₁ ∪ S₂) ≤ #(B + B) := Finset.card_le_card hunion_sub
  rw [hS₁_card, hS₂_card, hB_card] at hsum
  rw [hBB_card] at hunion_le
  omega

/-- Any nonempty finite `A ⊆ ℤ^D` with `#(A + A) < (3 / 2) * #A` is a singleton. -/
theorem exists_eq_singleton_of_card_add_lt_three_halves {D : ℕ} {A : Finset (Fin D → ℤ)}
    (hA : A.Nonempty) (hlt : (#(A + A) : ℝ) < (3 / 2 : ℝ) * (#A : ℝ)) :
    ∃ a : Fin D → ℤ, A = {a} := by
  have hlow : 2 * #A - 1 ≤ #(A + A) := two_mul_card_sub_one_le_card_add_int hA
  have hcard_pos : 1 ≤ #A := hA.card_pos
  have hcard1 : #A = 1 := by
    by_contra hne
    have hnat : 3 * #A ≤ 2 * #(A + A) := by omega
    have hreal : (3 : ℝ) * (#A : ℝ) ≤ 2 * (#(A + A) : ℝ) := by exact_mod_cast hnat
    linarith
  exact Finset.card_eq_one.mp hcard1

end FiberAndSmallSumsetSteps

end Papers.arxiv_2306_13403

end
