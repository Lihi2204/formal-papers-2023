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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Freiman's `< 3/2` Theorem, Atom Concentration, and Near-Uniform Coupling

This module formalizes Freiman's `< 3/2` doubling subgroup theorem, the concentrated-atom entropy
bound (Lemma 5.1), and the repaired `ℓ¹` coupling lemma (Lemma 5.3) from Section 5 of
Green–Manners–Tao, *Sumsets and entropy revisited* (`arXiv:2306.13403`).

## Main declarations

- `Papers.arxiv_2306_13403.freiman_addSubgroup_of_card_sub_lt`: Freiman's `< 3/2` doubling theorem
  showing that `S - S` is an `AddSubgroup G` and `S` lies in a single coset of it.
- `Papers.arxiv_2306_13403.pmfEntropy_le_two_mul_entropicRuzsaDist_of_atom` and
  `Papers.arxiv_2306_13403.exists_delta_pmfEntropy_le_two_mul_entropicRuzsaDist`:
  concentrated-atom entropy bound `H(X) ≤ 2 d_ent(X, X)` when `P(X = x₀) ≥ 1 - 1 / 20`.
- `Papers.arxiv_2306_13403.exists_coupling_of_sum_l1_le_one`: existence of a coupling
  `(X, Y)` on a finite abelian group `H` with prescribed marginals `p₁, p₂` and difference `p₃`
  whenever `‖p₁ - u_H‖₁ + ‖p₂ - u_H‖₁ + ‖p₃ - u_H‖₁ ≤ 1`.

## Source correspondence

In `main.tex` (`arXiv:2306.13403`):
- Section 5 (`\label{sec-4-very-small}`, lines 525–532):
  `freiman_addSubgroup_of_card_sub_lt`.
- Lemma 5.1: `pmfEntropy_le_two_mul_entropicRuzsaDist_of_atom`,
  `exists_delta_pmfEntropy_le_two_mul_entropicRuzsaDist`.
- Lemma 5.3 (`\label{lem:lp}`, Eq. (5.10) `\label{total-tv-bound}`):
  `exists_coupling_of_sum_l1_le_one`.

## Formalization Notes

- In Lemma 5.3 (`\label{lem:lp}`, Eq. (5.10) `\label{total-tv-bound}`), `main.tex` writes the
  `ℓ²` norm `‖p₂ - u_H‖₂` on the middle term, for which `ErrataCounterexamples.lean` gives an
  explicit counterexample (`counterexample_lem_lp_l2_middle`) on `ZMod 4`. The proof in `main.tex`
  actually establishes the `ℓ¹` condition `‖p₁ - u_H‖₁ + ‖p₂ - u_H‖₁ + ‖p₃ - u_H‖₁ ≤ 1`, which
  is the version formalized in `exists_coupling_of_sum_l1_le_one` and used for Lemma 5.2.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Pointwise Combinatorics.Additive
open Finset MeasureTheory Set InformationTheory

namespace Papers.arxiv_2306_13403

section Helpers

private lemma pmf_eq_pure_of_support_subset_singleton {α : Type*} {p : PMF α} {a : α}
    (hsupp : p.support ⊆ ({a} : Set α)) : p = PMF.pure a := by
  ext x
  by_cases hx : x = a
  · subst hx
    rw [PMF.pure_apply, ite_eq_left rfl, ← p.tsum_coe]
    exact (tsum_eq_single x fun y hy ↦ (p.apply_eq_zero_iff y).2 fun h ↦ hy (hsupp h)).symm
  · rw [PMF.pure_apply, ite_eq_right hx]
    exact (p.apply_eq_zero_iff x).2 fun h ↦ hx (hsupp h)

private lemma pmf_eq_pure_of_map_const {α β : Type*} {p : PMF α} {f : α → β} {y₀ : β}
    (hf : ∀ x ∈ p.support, f x = y₀) : p.map f = PMF.pure y₀ := by
  refine pmf_eq_pure_of_support_subset_singleton fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff f p y).1 hy
  exact hf x hx

private lemma sum_toReal_eq_one_of_supp_subset {α : Type*} {p : PMF α} {s : Finset α}
    (hs : p.support ⊆ (s : Set α)) : ∑ x ∈ s, (p x).toReal = 1 := by
  have h1 : ∑ x ∈ s, p x = 1 := by
    rw [← p.tsum_coe]
    exact (tsum_eq_sum fun x hx ↦ (p.apply_eq_zero_iff x).2 fun h ↦ hx (hs h)).symm
  rw [← ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x, h1, ENNReal.toReal_one]

private lemma binEntropy_le_mul_log_inv_add {u : ℝ} (hu₀ : 0 < u) (hu₁ : u ≤ 1 / 2) :
    Real.binEntropy u ≤ u * Real.log (1 / u) + u := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  have h1mu_pos : 0 < 1 - u := by linarith
  have hlog_le : -Real.log (1 - u) ≤ u / (1 - u) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu_pos)
    rw [Real.log_inv] at h
    have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
    linarith
  have hterm2 : -(1 - u) * Real.log (1 - u) ≤ u := by
    have : -(1 - u) * Real.log (1 - u) = (1 - u) * (-Real.log (1 - u)) := by ring
    rw [this]
    calc (1 - u) * (-Real.log (1 - u)) ≤ (1 - u) * (u / (1 - u)) :=
          mul_le_mul_of_nonneg_left hlog_le h1mu_pos.le
      _ = u := mul_div_cancel₀ u h1mu_pos.ne'
  rw [one_div, Real.log_inv]; linarith

end Helpers

section FreimanSubgroup

variable {G : Type*} [AddCommGroup G]

/-- **Freiman's $< \frac{3}{2}$ doubling subgroup theorem**: if $S$ is a nonempty finite subset of
an additive commutative group with $|S - S| < \frac{3}{2}|S|$, then $S - S$ is the carrier of an
additive subgroup $H \le G$ and $S$ is contained in a single coset of $H$ (equivalently, the
pushforward of $U_S$ to $G / H$ has zero Shannon entropy). -/
theorem freiman_addSubgroup_of_card_sub_lt [DecidableEq G] {S : Finset G} (hS : S.Nonempty)
    (hlt : (#(S - S) : ℝ) < (3 / 2 : ℝ) * (#S : ℝ)) :
    ∃ (H : AddSubgroup G), (H : Set G) = ((S - S : Finset G) : Set G) ∧
      pmfEntropy ((PMF.uniformFinset S hS).map (QuotientAddGroup.mk' H)) = 0 := by
  have hlt_nat : 2 * #(S - S) < 3 * #S := by
    have hreal : (2 : ℝ) * (#(S - S) : ℝ) < (3 : ℝ) * (#S : ℝ) := by linarith
    exact_mod_cast hreal
  have hhalf : ∀ a b : G, a ∈ S → b ∈ S →
      #S < 2 * #(S.filter fun v ↦ b - v ∈ S.image (a - ·)) := fun a b ha hb ↦ by
    let V := S.filter fun v ↦ b - v ∈ S.image (a - ·)
    let A := S.image (a - ·)
    let B := S.image (b - ·)
    have hV_img : V.image (b - ·) = A ∩ B := by
      ext z
      simp only [V, A, B, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun ⟨v, ⟨hvS, hvA⟩, hz⟩ ↦ ⟨hz ▸ hvA, v, hvS, hz⟩,
        fun ⟨hzA, v, hvS, hz⟩ ↦ ⟨v, ⟨hvS, hz.symm ▸ hzA⟩, hz⟩⟩
    have hcardV : #V = #(A ∩ B) := by
      rw [← hV_img, Finset.card_image_of_injective V (sub_right_injective (b := b))]
    have hAB_sub : A ∪ B ⊆ S - S := fun z hz ↦ by
      rcases Finset.mem_union.1 hz with hzA | hzB
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hzA; exact Finset.sub_mem_sub ha hu
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hzB; exact Finset.sub_mem_sub hb hv
    have hcardA : #A = #S := Finset.card_image_of_injective S (sub_right_injective (b := a))
    have hcardB : #B = #S := Finset.card_image_of_injective S (sub_right_injective (b := b))
    have hunion := Finset.card_union_add_card_inter A B
    have hle := Finset.card_le_card hAB_sub
    have hcard_inter : #(A ∪ B) + #V = 2 * #S := by rw [hcardV, hunion, hcardA, hcardB]; ring
    change #S < 2 * #V
    omega
  have hzero : (0 : G) ∈ ((S - S : Finset G) : Set G) := by
    obtain ⟨s, hs⟩ := hS
    rw [Finset.mem_coe, ← sub_self s]; exact Finset.sub_mem_sub hs hs
  have hneg : ∀ {z : G}, z ∈ ((S - S : Finset G) : Set G) →
      -z ∈ ((S - S : Finset G) : Set G) := fun hz ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.1 (Finset.mem_coe.1 hz)
    rw [Finset.mem_coe, neg_sub]; exact Finset.sub_mem_sub hb ha
  have hadd : ∀ {z₁ z₂ : G}, z₁ ∈ ((S - S : Finset G) : Set G) →
      z₂ ∈ ((S - S : Finset G) : Set G) → z₁ + z₂ ∈ ((S - S : Finset G) : Set G) := by
    intro z₁ z₂ hz₁ hz₂
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_sub.1 (Finset.mem_coe.1 hz₁)
    obtain ⟨x', hx', y', hy', rfl⟩ := Finset.mem_sub.1 (Finset.mem_coe.1 hz₂)
    let V := S.filter fun v ↦ y - v ∈ S.image (x - ·)
    let U' := S.filter fun u' ↦ x' - u' ∈ S.image (y' - ·)
    have hV := hhalf x y hx hy
    have hU' := hhalf y' x' hy' hx'
    have hVU_sub : V ∪ U' ⊆ S :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hunion := Finset.card_union_add_card_inter V U'
    have hle := Finset.card_le_card hVU_sub
    have hinter_pos : 0 < #(V ∩ U') := by
      change #S < 2 * #V at hV; change #S < 2 * #U' at hU'; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.1 hinter_pos
    rcases Finset.mem_inter.1 hw with ⟨hwV, hwU'⟩
    obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hwV).2
    obtain ⟨v', hv', hv'_eq⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hwU').2
    have hsum_eq : (x - y) + (x' - y') = u - v' := by
      have h1 : x - y = u - w := by
        calc x - y = (x - u) + u - y := by abel
          _ = (y - w) + u - y := by rw [hu_eq]
          _ = u - w := by abel
      have h2 : x' - y' = w - v' := by
        calc x' - y' = (x' - w) + w - y' := by abel
          _ = (y' - v') + w - y' := by rw [hv'_eq]
          _ = w - v' := by abel
      rw [h1, h2]; abel
    rw [Finset.mem_coe, hsum_eq]; exact Finset.sub_mem_sub hu hv'
  let H : AddSubgroup G :=
    { carrier := ((S - S : Finset G) : Set G)
      zero_mem' := hzero
      add_mem' := hadd
      neg_mem' := hneg }
  refine ⟨H, rfl, ?_⟩
  have ⟨s₀, hs₀⟩ := hS
  have hmap : (PMF.uniformFinset S hS).map (QuotientAddGroup.mk' H) =
      PMF.pure (QuotientAddGroup.mk' H s₀) := by
    refine pmf_eq_pure_of_map_const fun s hs ↦ ?_
    rw [PMF.support_uniformFinset, Finset.mem_coe] at hs
    have hmem : -s₀ + s ∈ H := by
      change -s₀ + s ∈ ((S - S : Finset G) : Set G)
      rw [Finset.mem_coe, show -s₀ + s = s - s₀ by abel]
      exact Finset.sub_mem_sub hs hs₀
    exact (QuotientAddGroup.eq.2 hmem).symm
  rw [hmap, pmfEntropy_pure]

end FreimanSubgroup

section AtomConcentration

private lemma binEntropy_ge_mul_log_inv_add {p : ℝ} (hp₁ : p < 1) :
    p * (Real.log (1 / p) + 1 - p) ≤ Real.binEntropy p := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp₁
  have hlog : Real.log (1 - p) ≤ -p := by
    have h := Real.log_le_sub_one_of_pos h1mp_pos; linarith
  have hterm2 : p * (1 - p) ≤ -(1 - p) * Real.log (1 - p) := by
    have := mul_le_mul_of_nonneg_left (neg_le_neg hlog) h1mp_pos.le; linarith
  rw [one_div, Real.log_inv]; nlinarith

private lemma two_mul_binEntropy_ineq {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1 / 20) :
    2 * p * (1 - p) * Real.log 2 + Real.binEntropy (p ^ 2) ≤ (1 / 2 - p) * Real.binEntropy p := by
  rcases eq_or_lt_of_le hp₀ with rfl | hp_pos
  · simp
  have hp_lt1 : p < 1 := by linarith
  have hp2_pos : 0 < p ^ 2 := sq_pos_of_pos hp_pos
  have hp2_le : p ^ 2 ≤ 1 / 2 := by nlinarith
  have hlog20 : (299 / 100 : ℝ) < Real.log 20 := by
    rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hlog_inv_ge : (299 / 100 : ℝ) < Real.log (1 / p) :=
    hlog20.trans_le (Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hp_pos]; linarith))
  have hlog2_ub : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hbin_lo := binEntropy_ge_mul_log_inv_add hp_lt1
  have hbin_sq : Real.binEntropy (p ^ 2) ≤ 2 * p ^ 2 * Real.log (1 / p) + p ^ 2 := by
    have h := binEntropy_le_mul_log_inv_add hp2_pos hp2_le
    have hlog_sq : Real.log (1 / p ^ 2) = 2 * Real.log (1 / p) := by
      rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow, Nat.cast_ofNat]; ring
    rw [hlog_sq] at h; linarith
  have hrhs_ge : p * ((1 / 2 - p) * (Real.log (1 / p) + 1 - p)) ≤
      (1 / 2 - p) * Real.binEntropy p := by
    calc p * ((1 / 2 - p) * (Real.log (1 / p) + 1 - p))
        = (1 / 2 - p) * (p * (Real.log (1 / p) + 1 - p)) := by ring
      _ ≤ (1 / 2 - p) * Real.binEntropy p := mul_le_mul_of_nonneg_left hbin_lo (by linarith)
  have hlhs_le : 2 * p * (1 - p) * Real.log 2 + Real.binEntropy (p ^ 2) ≤
      p * (2 * (1 - p) * (7 / 10) + 2 * p * Real.log (1 / p) + p) := by
    have h1 := mul_le_mul_of_nonneg_left hlog2_ub.le (by nlinarith : 0 ≤ 2 * p * (1 - p))
    linarith
  have hdiff : 0 ≤ (1 / 2 - p) * (Real.log (1 / p) + 1 - p) -
      (2 * (1 - p) * (7 / 10) + 2 * p * Real.log (1 / p) + p) := by
    have hL := mul_le_mul_of_nonneg_left hlog_inv_ge.le (by linarith : 0 ≤ 1 / 2 - 3 * p)
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hdiff hp_pos.le
  linarith

private lemma pmfEntropy_map_bool_eq_binEntropy {α : Type*} (p : PMF α) (ind : α → Bool) :
    pmfEntropy (p.map ind) = Real.binEntropy ((p.map ind) true).toReal := by
  have hsupp : (p.map ind).support ⊆ ({true, false} : Finset Bool) := fun b _ ↦ by cases b <;> simp
  have hsum1 : ((p.map ind) true).toReal + ((p.map ind) false).toReal = 1 := by
    have h1 : (p.map ind) true + (p.map ind) false = 1 := by
      rw [← (p.map ind).tsum_coe, tsum_fintype,
        show (Finset.univ : Finset Bool) = {true, false} by decide,
        Finset.sum_pair (by decide : true ≠ false)]
    rw [← ENNReal.toReal_add ((p.map ind).apply_ne_top _) ((p.map ind).apply_ne_top _), h1,
      ENNReal.toReal_one]
  rw [pmfEntropy_eq_sum_finset hsupp, Finset.sum_pair (by decide : true ≠ false),
    show ((p.map ind) false).toReal = 1 - ((p.map ind) true).toReal by linarith,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

private lemma pmfEntropy_cond_le_sub_of_bool {α β : Type*} {p : PMF α} (hp : p.support.Finite)
    (f : α → β) (g : α → Bool) (hT : p.map g true ≠ 0) (hF : p.map g false ≠ 0) :
    (p.map g false).toReal * pmfEntropy ((p.fiberCond g false hF).map f) +
      (p.map g true).toReal * pmfEntropy ((p.fiberCond g true hT).map f) ≤
      pmfEntropy (p.map f) := by
  classical
  let Q := p.map fun a ↦ (f a, g a)
  have hQ_fin : Q.support.Finite := by rw [PMF.support_map]; exact hp.image _
  have hQ_fst : Q.map Prod.fst = p.map f := by rw [PMF.map_comp]; rfl
  have hQ_snd : Q.map Prod.snd = p.map g := by rw [PMF.map_comp]; rfl
  have hsubadd := pmfEntropy_le_add_map_fst_snd hQ_fin
  rw [hQ_fst, hQ_snd] at hsubadd
  have hgroup := pmfEntropy_grouping hQ_fin Prod.snd
    (s := ({true, false} : Finset Bool)) (fun b _ ↦ by cases b <;> simp)
  rw [Finset.sum_pair (by decide : true ≠ false)] at hgroup
  have hT' : Q.map Prod.snd true ≠ 0 := by rwa [hQ_snd]
  have hF' : Q.map Prod.snd false ≠ 0 := by rwa [hQ_snd]
  rw [dite_eq_left hT', dite_eq_left hF', hQ_snd] at hgroup
  have hfib_eq : ∀ (b : Bool) (hb : p.map g b ≠ 0) (hb' : Q.map Prod.snd b ≠ 0),
      pmfEntropy (Q.fiberCond Prod.snd b hb') = pmfEntropy ((p.fiberCond g b hb).map f) := by
    intro b hb hb'
    have hinj : Set.InjOn Prod.fst (Q.fiberCond Prod.snd b hb').support := by
      rintro ⟨x₁, b₁⟩ h₁ ⟨x₂, b₂⟩ h₂ (hx : x₁ = x₂)
      rw [PMF.support_fiberCond] at h₁ h₂
      have hb1 : b₁ = b := h₁.1
      have hb2 : b₂ = b := h₂.1
      subst hx hb1 hb2; rfl
    rw [← pmfEntropy_map_of_injOn hinj]
    congr 1; ext z
    rw [PMF.map_apply, PMF.map_apply, tsum_eq_single (z, b) fun ⟨x, b'⟩ hne ↦ by
      by_cases hx : z = x
      · subst hx
        have hbb' : b' ≠ b := fun h ↦ hne (by subst h; rfl)
        simp [PMF.fiberCond_apply, Set.mem_preimage, hbb']
      · simp [hx]]
    simp only [ite_true, PMF.fiberCond_apply, hQ_snd, Set.mem_preimage, Set.mem_singleton_iff,
      Set.indicator_of_mem]
    dsimp only [Q]
    rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a ↦ ?_
    by_cases hga : g a = b
    · by_cases hfa : z = f a
      · have hpair : (z, b) = (f a, g a) := by rw [hfa, hga]
        rw [ite_eq_left hpair, ite_eq_left hfa, Set.indicator_of_mem hga]
      · have hpair : ¬ (z, b) = (f a, g a) := fun h ↦ hfa (congrArg Prod.fst h)
        rw [ite_eq_right hpair, ite_eq_right hfa, zero_mul]
    · have hpair : ¬ (z, b) = (f a, g a) := fun h ↦ hga (congrArg Prod.snd h).symm
      rw [ite_eq_right hpair, Set.indicator_of_notMem hga, zero_mul, ite_self]
  rw [hfib_eq true hT hT', hfib_eq false hF hF'] at hgroup
  linarith

variable {G : Type*} [AddCommGroup G]

private lemma cond_sub_false_diff_le [DecidableEq G] {X : PMF G} (hX : X.support.Finite)
    {p : ℝ} (hp_def : p = 1 - (X 0).toReal) (hp_le : p ≤ 1 / 20)
    (hPA_F_real : ((X.prod X).map (fun xy : G × G ↦ decide (xy.1 ≠ 0 ∧ xy.2 ≠ 0)) false).toReal =
      1 - p ^ 2)
    (hAF : (X.prod X).map (fun xy : G × G ↦ decide (xy.1 ≠ 0 ∧ xy.2 ≠ 0)) false ≠ 0) :
    let P := X.prod X
    let A : G × G → Bool := fun xy ↦ decide (xy.1 ≠ 0 ∧ xy.2 ≠ 0)
    let R := P.fiberCond A false hAF
    let sub : G × G → G := fun xy ↦ xy.1 - xy.2
    (1 - p ^ 2) * pmfEntropy R - (1 - p ^ 2) * pmfEntropy (R.map sub) ≤
      2 * p * (1 - p) * Real.log 2 := by
  intro P A R sub
  have hP_fin : P.support.Finite := by rw [PMF.support_prod]; exact hX.prod hX
  have hR_fin : R.support.Finite :=
    hP_fin.subset fun xy hxy ↦ (by rw [PMF.support_fiberCond] at hxy; exact hxy.2)
  have hRsub_fin : (R.map sub).support.Finite := by rw [PMF.support_map]; exact hR_fin.image sub
  let s : Finset G := insert 0 hRsub_fin.toFinset
  have hs_supp : (R.map sub).support ⊆ (s : Set G) := fun z hz ↦
    Finset.mem_coe.2 (Finset.mem_insert_of_mem (hRsub_fin.mem_toFinset.2 hz))
  have hR_group := pmfEntropy_grouping hR_fin sub hs_supp
  have hR_fib_bound : ∀ z ∈ s, (if hz : R.map sub z ≠ 0 then
      (R.map sub z).toReal * pmfEntropy (R.fiberCond sub z hz) else 0) ≤
      if z = 0 then 0 else (R.map sub z).toReal * Real.log 2 := fun z _ ↦ by
    have hzero_or : ∀ x y : G, A (x, y) = false → x = 0 ∨ y = 0 := fun x y hA ↦ by
      by_contra h; push Not at h
      have hAt : A (x, y) = true := by simp [A, h.1, h.2]
      rw [hAt] at hA; contradiction
    by_cases hz : R.map sub z ≠ 0
    · rw [dite_eq_left hz]
      by_cases hz0 : z = 0
      · subst hz0; rw [ite_eq_left rfl]
        have hsupp0 : (R.fiberCond sub 0 hz).support ⊆
            (({(0, 0)} : Finset (G × G)) : Set (G × G)) := by
          rintro ⟨x, y⟩ hxy; rw [PMF.support_fiberCond, PMF.support_fiberCond] at hxy
          have hxy_eq : x = y := sub_eq_zero.1 hxy.1
          rcases hzero_or x y hxy.2.1 with rfl | rfl
          · simp [hxy_eq]
          · simp [hxy_eq.symm]
        have hle0 : pmfEntropy (R.fiberCond sub 0 hz) ≤ 0 := by
          simpa using pmfEntropy_le_log_card hsupp0
        rw [le_antisymm hle0 (pmfEntropy_nonneg _), mul_zero]
      · rw [ite_eq_right hz0]
        have hsupp2 : (R.fiberCond sub z hz).support ⊆
            (({(z, 0), (0, -z)} : Finset (G × G)) : Set (G × G)) := by
          rintro ⟨x, y⟩ hxy; rw [PMF.support_fiberCond, PMF.support_fiberCond] at hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff, Prod.mk.injEq]
          rcases hzero_or x y hxy.2.1 with rfl | rfl
          · right; refine ⟨rfl, ?_⟩
            have hsub : (0 : G) - y = z := hxy.1
            rw [zero_sub] at hsub; rw [← hsub, neg_neg]
          · left; refine ⟨?_, rfl⟩
            have hsub : x - (0 : G) = z := hxy.1
            rwa [sub_zero] at hsub
        have hle2 : pmfEntropy (R.fiberCond sub z hz) ≤ Real.log 2 :=
          (pmfEntropy_le_log_card hsupp2).trans (Real.log_le_log
            (Nat.cast_pos.mpr (Finset.insert_nonempty _ _).card_pos)
            (by exact_mod_cast Finset.card_le_two))
        exact mul_le_mul_of_nonneg_left hle2 ENNReal.toReal_nonneg
    · rw [dite_eq_right hz]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num))
  have hsum_R_le : ∑ z ∈ s, (if hz : R.map sub z ≠ 0 then
      (R.map sub z).toReal * pmfEntropy (R.fiberCond sub z hz) else 0) ≤
      (1 - (R.map sub 0).toReal) * Real.log 2 := by
    have hsum1 := sum_toReal_eq_one_of_supp_subset hs_supp
    have h0_mem : (0 : G) ∈ s := Finset.mem_insert_self 0 _
    have hsum_nz : ∑ z ∈ s, (if z = 0 then 0 else (R.map sub z).toReal) =
        1 - (R.map sub 0).toReal := by
      have hsplit : ∑ z ∈ s, (if z = 0 then (R.map sub z).toReal else 0) +
          ∑ z ∈ s, (if z = 0 then 0 else (R.map sub z).toReal) = 1 := by
        rw [← hsum1, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> ring
      have hsum0 : ∑ z ∈ s, (if z = 0 then (R.map sub z).toReal else 0) = (R.map sub 0).toReal := by
        rw [Finset.sum_eq_single 0 (fun z _ hz0 ↦ ite_eq_right hz0) (fun h ↦ (h h0_mem).elim),
          ite_eq_left rfl]
      linarith
    calc ∑ z ∈ s, _ ≤ ∑ z ∈ s, (if z = 0 then 0 else (R.map sub z).toReal * Real.log 2) :=
          Finset.sum_le_sum hR_fib_bound
      _ = (∑ z ∈ s, (if z = 0 then 0 else (R.map sub z).toReal)) * Real.log 2 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> simp
      _ = (1 - (R.map sub 0).toReal) * Real.log 2 := by rw [hsum_nz]
  have hRsub_0_eq : R.map sub 0 = P (0, 0) * (P.map A false)⁻¹ := by
    rw [PMF.map_apply, tsum_eq_single ((0 : G), (0 : G)) fun ⟨x, y⟩ hxy ↦ by
      by_cases hsub0 : 0 = sub (x, y)
      · have heq : x = y := sub_eq_zero.1 hsub0.symm
        subst heq
        have hnot0 : x ≠ 0 := fun h ↦ hxy (by subst h; rfl)
        have hAt : A (x, x) = true := by simp [A, hnot0]
        dsimp only [R]; rw [PMF.fiberCond_apply]; simp [Set.mem_preimage, hAt]
      · rw [ite_eq_right hsub0]]
    have hAf : A (0, 0) = false := by simp [A]
    have h00 : (0 : G) = sub (0, 0) := (sub_self 0).symm
    dsimp only [R]; rw [ite_eq_left h00, PMF.fiberCond_apply]
    simp [Set.mem_preimage, hAf]
  have h1mp2_pos : 0 < 1 - p ^ 2 := by
    have hx₀_le1 : (X 0).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (X.coe_le_one 0)
    have hp_nn : 0 ≤ p := by rw [hp_def]; linarith
    nlinarith
  have hRsub_0_real : (1 - p ^ 2) * (1 - (R.map sub 0).toReal) = 2 * p * (1 - p) := by
    have hR0_real : (R.map sub 0).toReal = (1 - p) ^ 2 / (1 - p ^ 2) := by
      rw [hRsub_0_eq, ENNReal.toReal_mul, ENNReal.toReal_inv, hPA_F_real]
      have hX0 : (X 0).toReal = 1 - p := by rw [hp_def]; ring
      have hP00 : (P (0, 0)).toReal = (1 - p) ^ 2 := by
        simp only [P, PMF.prod_apply, ENNReal.toReal_mul, hX0]; ring
      rw [hP00, div_eq_mul_inv]
    rw [hR0_real]; field_simp [h1mp2_pos.ne']; ring
  have h1 : pmfEntropy R - pmfEntropy (R.map sub) ≤ (1 - (R.map sub 0).toReal) * Real.log 2 := by
    linarith
  calc (1 - p ^ 2) * pmfEntropy R - (1 - p ^ 2) * pmfEntropy (R.map sub)
      = (1 - p ^ 2) * (pmfEntropy R - pmfEntropy (R.map sub)) := by ring
    _ ≤ (1 - p ^ 2) * ((1 - (R.map sub 0).toReal) * Real.log 2) :=
        mul_le_mul_of_nonneg_left h1 h1mp2_pos.le
    _ = ((1 - p ^ 2) * (1 - (R.map sub 0).toReal)) * Real.log 2 := by ring
    _ = 2 * p * (1 - p) * Real.log 2 := by rw [hRsub_0_real]

private lemma pmfEntropy_le_two_mul_entropicRuzsaDist_zero_atom {X : PMF G} (hX : X.support.Finite)
    (hx₀ : 1 - (1 / 20 : ℝ) ≤ (X 0).toReal) :
    pmfEntropy X ≤ 2 * entropicRuzsaDist X X := by
  classical
  let p : ℝ := 1 - (X 0).toReal
  have hx₀_le1 : (X 0).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (X.coe_le_one 0)
  have hp_nn : 0 ≤ p := sub_nonneg.mpr hx₀_le1
  have hp_le : p ≤ 1 / 20 := by dsimp only [p]; linarith
  rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
  · have hx₀_one : X 0 = 1 := by
      rw [← ENNReal.toReal_eq_one_iff]; dsimp only [p] at hp0; linarith
    have hX_pure : X = PMF.pure 0 := by
      ext x
      by_cases hx : x = 0
      · subst hx; simp [hx₀_one]
      · have hle : X x + X 0 ≤ 1 := by
          rw [← X.tsum_coe, ← Finset.sum_pair hx]
          exact sum_le_tsum ({x, 0} : Finset G)
        rw [hx₀_one] at hle
        have hle0 : X x + 1 ≤ 0 + 1 := by simpa using hle
        have h0 : X x = 0 :=
          le_antisymm ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 hle0) zero_le
        simp [h0, PMF.pure_apply, hx]
    rw [hX_pure, entropicRuzsaDist_pure_right, pmfEntropy_pure]; norm_num
  have hp_lt1 : p < 1 := by linarith
  let ind : G → Bool := fun x ↦ decide (x ≠ 0)
  have hind_F : (X.map ind) false = X 0 := by
    rw [PMF.map_apply, tsum_eq_single (0 : G) fun x hx ↦ by simp [ind, hx]]; simp [ind]
  have hind_sum : (X.map ind) true + (X.map ind) false = 1 := by
    rw [← (X.map ind).tsum_coe, tsum_fintype,
      show (Finset.univ : Finset Bool) = {true, false} by decide,
      Finset.sum_pair (by decide : true ≠ false)]
  have hind_F_real : ((X.map ind) false).toReal = 1 - p := by rw [hind_F]; dsimp only [p]; ring
  have hind_T_real : ((X.map ind) true).toReal = p := by
    have hsum_real : ((X.map ind) true).toReal + ((X.map ind) false).toReal = 1 := by
      rw [← ENNReal.toReal_add ((X.map ind).apply_ne_top _) ((X.map ind).apply_ne_top _),
        hind_sum, ENNReal.toReal_one]
    linarith
  have hyT : X.map ind true ≠ 0 := fun h ↦ by
    have : ((X.map ind) true).toReal = 0 := by simp [h]
    linarith
  have hyF : X.map ind false ≠ 0 := fun h ↦ by
    have : ((X.map ind) false).toReal = 0 := by simp [h]
    linarith
  have hI_ent : pmfEntropy (X.map ind) = Real.binEntropy p := by
    rw [pmfEntropy_map_bool_eq_binEntropy, hind_T_real]
  have hI_le_X : Real.binEntropy p ≤ pmfEntropy X := hI_ent ▸ pmfEntropy_map_le hX ind
  let Xnz := X.fiberCond ind true hyT
  have hXnz_fin : Xnz.support.Finite :=
    hX.subset fun x hx ↦ (by rw [PMF.support_fiberCond] at hx; exact hx.2)
  have hX_fibF : X.fiberCond ind false hyF = PMF.pure 0 :=
    pmf_eq_pure_of_support_subset_singleton fun x hx ↦ by
      rw [PMF.support_fiberCond] at hx; simpa [ind] using hx.1
  have hX_group : pmfEntropy X = Real.binEntropy p + p * pmfEntropy Xnz := by
    have hgr := pmfEntropy_grouping hX ind (s := ({true, false} : Finset Bool))
      (fun b _ ↦ by cases b <;> simp)
    rw [Finset.sum_pair (by decide : true ≠ false), dite_eq_left hyT, dite_eq_left hyF,
      hI_ent, hind_T_real, hX_fibF, pmfEntropy_pure, mul_zero, add_zero] at hgr
    exact hgr
  let P := X.prod X
  have hP_fin : P.support.Finite := by rw [PMF.support_prod]; exact hX.prod hX
  let A : G × G → Bool := fun xy ↦ decide (xy.1 ≠ 0 ∧ xy.2 ≠ 0)
  have hPA_T : P.map A true = X.map ind true * X.map ind true := by
    rw [PMF.map_apply, _root_.tsum_prod', PMF.map_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x ↦ ?_; rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun y ↦ ?_
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [P, A, ind, hx, hy]
  have hPA_sum : P.map A true + P.map A false = 1 := by
    rw [← (P.map A).tsum_coe, tsum_fintype,
      show (Finset.univ : Finset Bool) = {true, false} by decide,
      Finset.sum_pair (by decide : true ≠ false)]
  have hPA_T_real : (P.map A true).toReal = p ^ 2 := by
    rw [hPA_T, ENNReal.toReal_mul, hind_T_real, sq]
  have hPA_F_real : (P.map A false).toReal = 1 - p ^ 2 := by
    have hsum_real : (P.map A true).toReal + (P.map A false).toReal = 1 := by
      rw [← ENNReal.toReal_add ((P.map A).apply_ne_top _) ((P.map A).apply_ne_top _),
        hPA_sum, ENNReal.toReal_one]
    linarith
  have hAT : P.map A true ≠ 0 := fun h ↦ by
    have : (P.map A true).toReal = 0 := by simp [h]
    nlinarith
  have hAF : P.map A false ≠ 0 := fun h ↦ by
    have : (P.map A false).toReal = 0 := by simp [h]
    nlinarith
  have hPA_ent : pmfEntropy (P.map A) = Real.binEntropy (p ^ 2) := by
    rw [pmfEntropy_map_bool_eq_binEntropy, hPA_T_real]
  have hP_fibT : P.fiberCond A true hAT = Xnz.prod Xnz := by
    ext ⟨x, y⟩
    rw [PMF.fiberCond_apply, PMF.prod_apply, PMF.fiberCond_apply, PMF.fiberCond_apply, hPA_T,
      ENNReal.mul_inv (Or.inl hyT) (Or.inl ((X.map ind).apply_ne_top _))]
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [P, A, ind, hx, hy]; ring
  let R := P.fiberCond A false hAF
  have hP_group : 2 * pmfEntropy X = Real.binEntropy (p ^ 2) +
      (1 - p ^ 2) * pmfEntropy R + 2 * p ^ 2 * pmfEntropy Xnz := by
    have hgr := pmfEntropy_grouping hP_fin A (s := ({true, false} : Finset Bool))
      (fun b _ ↦ by cases b <;> simp)
    rw [pmfEntropy_prod hX hX, Finset.sum_pair (by decide : true ≠ false),
      dite_eq_left hAT, dite_eq_left hAF, hPA_ent, hPA_T_real, hPA_F_real, hP_fibT,
      pmfEntropy_prod hXnz_fin hXnz_fin] at hgr
    linarith
  let sub : G × G → G := fun xy ↦ xy.1 - xy.2
  have hsub_cond := pmfEntropy_cond_le_sub_of_bool hP_fin sub A hAT hAF
  have hfibT_sub : (P.fiberCond A true hAT).map sub = Xnz.subConv Xnz := by rw [hP_fibT]; rfl
  rw [show P.map sub = X.subConv X from rfl, hfibT_sub, hPA_F_real, hPA_T_real] at hsub_cond
  have hstar5 : (1 - p ^ 2) * pmfEntropy (R.map sub) + p ^ 2 * pmfEntropy Xnz ≤
      pmfEntropy (X.subConv X) := by
    have := mul_le_mul_of_nonneg_left (pmfEntropy_le_pmfEntropy_subConv_left hXnz_fin hXnz_fin)
      (sq_nonneg p)
    linarith
  have hR_diff_le := cond_sub_false_diff_le hX (p := p) rfl hp_le hPA_F_real hAF
  change (1 - p ^ 2) * pmfEntropy R - (1 - p ^ 2) * pmfEntropy (R.map sub) ≤
    2 * p * (1 - p) * Real.log 2 at hR_diff_le
  have hcomb : (2 - p) * pmfEntropy X = (1 - p ^ 2) * pmfEntropy R +
      p ^ 2 * pmfEntropy Xnz + Real.binEntropy (p ^ 2) - p * Real.binEntropy p := by
    calc (2 - p) * pmfEntropy X = 2 * pmfEntropy X - p * pmfEntropy X := by ring
      _ = _ := by rw [hP_group, hX_group]; ring
  have hineq_53 : (2 - p) * pmfEntropy X + p * Real.binEntropy p -
      2 * p * (1 - p) * Real.log 2 - Real.binEntropy (p ^ 2) ≤ pmfEntropy (X.subConv X) := by
    linarith
  have hineq_54 := two_mul_binEntropy_ineq hp_nn hp_le
  have h55 := mul_le_mul_of_nonneg_left hI_le_X (by linarith : 0 ≤ 1 / 2 - 2 * p)
  have hpX_nn : 0 ≤ p * pmfEntropy X := mul_nonneg hp_nn (pmfEntropy_nonneg X)
  have h32 : (3 / 2 : ℝ) * pmfEntropy X ≤ pmfEntropy (X.subConv X) := by linarith
  rw [entropicRuzsaDist_def]; linarith

/-- **Concentrated-atom entropy bound**: if a finitely supported $G$-valued random variable $X$
places mass at least $1 - \frac{1}{20}$ on a single point $x_0 \in G$, then
$H(X) \le 2\, d_{\mathrm{ent}}(X, X)$. -/
theorem pmfEntropy_le_two_mul_entropicRuzsaDist_of_atom
    {X : PMF G} (hX : X.support.Finite) {x₀ : G}
    (hx₀ : 1 - (1 / 20 : ℝ) ≤ (X x₀).toReal) :
    pmfEntropy X ≤ 2 * entropicRuzsaDist X X := by
  classical
  let Y := X.map (· + (-x₀))
  have hY_fin : Y.support.Finite := by rw [PMF.support_map]; exact hX.image _
  have hY0 : Y 0 = X x₀ := by
    dsimp only [Y]
    rw [PMF.map_apply, tsum_eq_single x₀ fun x hx ↦ by
      simp [show 0 ≠ x + -x₀ from fun h ↦ hx (by
        calc x = (x + -x₀) + x₀ := by abel
          _ = 0 + x₀ := by rw [← h]
          _ = x₀ := zero_add x₀)]]
    simp
  have h_ent : pmfEntropy Y = pmfEntropy X :=
    pmfEntropy_map_of_injOn (add_left_injective (-x₀)).injOn
  have h_dist : entropicRuzsaDist Y Y = entropicRuzsaDist X X :=
    entropicRuzsaDist_map_add_right X X (-x₀) (-x₀)
  rw [← h_ent, ← h_dist]
  exact pmfEntropy_le_two_mul_entropicRuzsaDist_zero_atom hY_fin (by rwa [hY0])

end AtomConcentration

section AtomConcentrationExistential

/-- **Existential form of the concentrated-atom entropy bound**: there exists an absolute constant
$\delta_0 > 0$ such that any finitely supported $G$-valued random variable $X$ with an atom of mass
at least $1 - \delta_0$ satisfies $H(X) \le 2\, d_{\mathrm{ent}}(X, X)$. -/
theorem exists_delta_pmfEntropy_le_two_mul_entropicRuzsaDist :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {G : Type*} [AddCommGroup G] {X : PMF G},
      X.support.Finite → ∀ {x₀ : G}, 1 - δ₀ ≤ (X x₀).toReal →
      pmfEntropy X ≤ 2 * entropicRuzsaDist X X :=
  ⟨1 / 20, by norm_num, fun hX _ hx₀ ↦ pmfEntropy_le_two_mul_entropicRuzsaDist_of_atom hX hx₀⟩

end AtomConcentrationExistential

section CouplingLemma

private lemma sum_toReal_mul_sub_const {H : Type*} [Fintype H] (p : PMF H)
    (g : H → ℝ) (c : ℝ) :
    ∑ x : H, (p x).toReal * (g x - c) = (∑ x : H, (p x).toReal * g x) - c := by
  have h1 : ∑ x : H, (p x).toReal = 1 :=
    sum_toReal_eq_one_of_supp_subset (s := Finset.univ) (by simp)
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]

private lemma pair_weighted_ineq {a b α β : ℝ} (hab : 1 ≤ a + b) (ha : -1 ≤ a) (hb : -1 ≤ b)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (α + β) / 2 - (3 / 2 : ℝ) * |α - β| ≤ a * α + b * β := by
  rcases le_total α β with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have h1 : α ≤ (a + b) * α := le_mul_of_one_le_left hα hab
    have h2 : -(β - α) ≤ b * (β - α) := by
      have := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h); linarith
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have h1 : β ≤ (a + b) * β := le_mul_of_one_le_left hβ hab
    have h2 : -(α - β) ≤ a * (α - β) := by
      have := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h); linarith
    linarith

private lemma sum_mul_add_sum_mul_ge {H : Type*} [AddCommGroup H] [Fintype H]
    {p q : PMF H} {f g : H → ℝ} (e : H ≃ H)
    (hfg : ∀ y : H, 1 ≤ f y + g (e y)) (hf : ∀ y : H, -1 ≤ f y) (hg : ∀ z : H, -1 ≤ g z) :
    let u := PMF.uniformFintype H
    1 - (3 / 2 : ℝ) * ((∑ y : H, |(p y).toReal - (u y).toReal|) +
      (∑ z : H, |(q z).toReal - (u z).toReal|)) ≤
      (∑ y : H, (p y).toReal * f y) + (∑ z : H, (q z).toReal * g z) := by
  intro u
  have hsum_p : ∑ y : H, (p y).toReal = 1 :=
    sum_toReal_eq_one_of_supp_subset (s := Finset.univ) (by simp)
  have hsum_q : ∑ z : H, (q z).toReal = 1 :=
    sum_toReal_eq_one_of_supp_subset (s := Finset.univ) (by simp)
  have hu_const : ∀ y : H, (u y).toReal = (u (e y)).toReal := fun y ↦ by
    dsimp only [u]; rw [PMF.uniformFintype_apply, PMF.uniformFintype_apply]
  have hpoint : ∀ y : H,
      ((p y).toReal + (q (e y)).toReal) / 2 -
        (3 / 2 : ℝ) * (|(p y).toReal - (u y).toReal| + |(q (e y)).toReal - (u (e y)).toReal|) ≤
        (p y).toReal * f y + (q (e y)).toReal * g (e y) := fun y ↦ by
    have h1 := pair_weighted_ineq (hfg y) (hf y) (hg (e y))
      (ENNReal.toReal_nonneg (a := p y)) (ENNReal.toReal_nonneg (a := q (e y)))
    have habs : |(p y).toReal - (q (e y)).toReal| ≤
        |(p y).toReal - (u y).toReal| + |(q (e y)).toReal - (u (e y)).toReal| := by
      calc |(p y).toReal - (q (e y)).toReal|
          = |((p y).toReal - (u y).toReal) - ((q (e y)).toReal - (u (e y)).toReal)| := by
            rw [hu_const y]; ring_nf
        _ ≤ |(p y).toReal - (u y).toReal| + |(q (e y)).toReal - (u (e y)).toReal| :=
            abs_sub _ _
    linarith
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hpoint y
  have he_q : ∑ y : H, (q (e y)).toReal = ∑ z : H, (q z).toReal :=
    e.sum_comp fun z ↦ (q z).toReal
  have he_qg : ∑ y : H, (q (e y)).toReal * g (e y) = ∑ z : H, (q z).toReal * g z :=
    e.sum_comp fun z ↦ (q z).toReal * g z
  have he_tv : ∑ y : H, |(q (e y)).toReal - (u (e y)).toReal| =
      ∑ z : H, |(q z).toReal - (u z).toReal| :=
    e.sum_comp fun z ↦ |(q z).toReal - (u z).toReal|
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, he_q, he_qg, he_tv, hsum_p, hsum_q] at hsum
  linarith

private lemma hyperplane_nonneg_of_sum_l1_le_one {H : Type*} [AddCommGroup H] [Fintype H]
    {p₁ p₂ p₃ : PMF H} {f₁ f₂ f₃ : H → ℝ}
    (hsum : (∑ x : H, |(p₁ x).toReal - (PMF.uniformFintype H x).toReal|) +
      (∑ x : H, |(p₂ x).toReal - (PMF.uniformFintype H x).toReal|) +
      (∑ x : H, |(p₃ x).toReal - (PMF.uniformFintype H x).toReal|) ≤ 1)
    (hf : ∀ x y : H, 0 ≤ f₁ x + f₂ y + f₃ (x - y)) :
    0 ≤ (∑ x : H, (p₁ x).toReal * f₁ x) + (∑ y : H, (p₂ y).toReal * f₂ y) +
      (∑ z : H, (p₃ z).toReal * f₃ z) := by
  have hne : (Finset.univ : Finset H).Nonempty := Finset.univ_nonempty
  obtain ⟨x₁, _, hx₁⟩ := Finset.exists_min_image (Finset.univ : Finset H) f₁ hne
  obtain ⟨y₁, _, hy₁⟩ := Finset.exists_min_image (Finset.univ : Finset H) f₂ hne
  obtain ⟨z₁, _, hz₁⟩ := Finset.exists_min_image (Finset.univ : Finset H) f₃ hne
  let m₁ := f₁ x₁
  let m₂ := f₂ y₁
  let m₃ := f₃ z₁
  let m := (m₁ + m₂ + m₃) / 3
  let f'₁ : H → ℝ := fun x ↦ f₁ x - (m₁ - m)
  let f'₂ : H → ℝ := fun y ↦ f₂ y - (m₂ - m)
  let f'₃ : H → ℝ := fun z ↦ f₃ z - (m₃ - m)
  have hf'_sum : ∀ x y : H, 0 ≤ f'₁ x + f'₂ y + f'₃ (x - y) := fun x y ↦ by
    dsimp only [f'₁, f'₂, f'₃, m]; linarith [hf x y]
  have hf'_obj : (∑ x : H, (p₁ x).toReal * f'₁ x) + (∑ y : H, (p₂ y).toReal * f'₂ y) +
      (∑ z : H, (p₃ z).toReal * f'₃ z) =
      (∑ x : H, (p₁ x).toReal * f₁ x) + (∑ y : H, (p₂ y).toReal * f₂ y) +
      (∑ z : H, (p₃ z).toReal * f₃ z) := by
    dsimp only [f'₁, f'₂, f'₃]
    rw [sum_toReal_mul_sub_const, sum_toReal_mul_sub_const, sum_toReal_mul_sub_const]
    dsimp only [m]; ring
  rw [← hf'_obj]
  have hf'₁_min : ∀ x : H, m ≤ f'₁ x := fun x ↦ by
    dsimp only [f'₁, m₁]; linarith [hx₁ x (mem_univ x)]
  have hf'₂_min : ∀ y : H, m ≤ f'₂ y := fun y ↦ by
    dsimp only [f'₂, m₂]; linarith [hy₁ y (mem_univ y)]
  have hf'₃_min : ∀ z : H, m ≤ f'₃ z := fun z ↦ by
    dsimp only [f'₃, m₃]; linarith [hz₁ z (mem_univ z)]
  rcases le_or_gt 0 m with hm_nn | hm_neg
  · exact add_nonneg (add_nonneg
      (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg (hm_nn.trans (hf'₁_min x)))
      (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hm_nn.trans (hf'₂_min y))))
      (Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (hm_nn.trans (hf'₃_min z)))
  let c : ℝ := -m
  have hc_pos : 0 < c := neg_pos.mpr hm_neg
  let h₁ : H → ℝ := fun x ↦ f'₁ x / c
  let h₂ : H → ℝ := fun y ↦ f'₂ y / c
  let h₃ : H → ℝ := fun z ↦ f'₃ z / c
  have hh_sum : ∀ x y : H, 0 ≤ h₁ x + h₂ y + h₃ (x - y) := fun x y ↦ by
    dsimp only [h₁, h₂, h₃]; rw [← add_div, ← add_div]
    exact div_nonneg (hf'_sum x y) hc_pos.le
  have hh₁_lb : ∀ x : H, -1 ≤ h₁ x := fun x ↦ by rw [le_div_iff₀ hc_pos]; linarith [hf'₁_min x]
  have hh₂_lb : ∀ y : H, -1 ≤ h₂ y := fun y ↦ by rw [le_div_iff₀ hc_pos]; linarith [hf'₂_min y]
  have hh₃_lb : ∀ z : H, -1 ≤ h₃ z := fun z ↦ by rw [le_div_iff₀ hc_pos]; linarith [hf'₃_min z]
  have hx₁_eq : h₁ x₁ = -1 := by
    have : f'₁ x₁ = m := by dsimp only [f'₁, m₁]; ring
    dsimp only [h₁, c]; rw [this, div_neg, div_self hm_neg.ne]
  have hy₁_eq : h₂ y₁ = -1 := by
    have : f'₂ y₁ = m := by dsimp only [f'₂, m₂]; ring
    dsimp only [h₂, c]; rw [this, div_neg, div_self hm_neg.ne]
  have hz₁_eq : h₃ z₁ = -1 := by
    have : f'₃ z₁ = m := by dsimp only [f'₃, m₃]; ring
    dsimp only [h₃, c]; rw [this, div_neg, div_self hm_neg.ne]
  have h23 := sum_mul_add_sum_mul_ge (p := p₂) (q := p₃) (f := h₂) (g := h₃)
    (Equiv.subLeft x₁) (fun y ↦ by
      have := hh_sum x₁ y; rw [hx₁_eq] at this; change 1 ≤ h₂ y + h₃ (x₁ - y); linarith)
    hh₂_lb hh₃_lb
  have h13 := sum_mul_add_sum_mul_ge (p := p₁) (q := p₃) (f := h₁) (g := h₃)
    (Equiv.subRight y₁) (fun x ↦ by
      have := hh_sum x y₁; rw [hy₁_eq] at this; change 1 ≤ h₁ x + h₃ (x - y₁); linarith)
    hh₁_lb hh₃_lb
  have h12 := sum_mul_add_sum_mul_ge (p := p₁) (q := p₂) (f := h₁) (g := h₂)
    (Equiv.subRight z₁) (fun x ↦ by
      have := hh_sum x (x - z₁)
      have hsub : x - (x - z₁) = z₁ := by abel
      rw [hsub, hz₁_eq] at this; change 1 ≤ h₁ x + h₂ (x - z₁); linarith) hh₁_lb hh₂_lb
  have hh_obj_nn : 0 ≤ (∑ x : H, (p₁ x).toReal * h₁ x) + (∑ y : H, (p₂ y).toReal * h₂ y) +
      (∑ z : H, (p₃ z).toReal * h₃ z) := by linarith
  have hscale : (∑ x : H, (p₁ x).toReal * f'₁ x) + (∑ y : H, (p₂ y).toReal * f'₂ y) +
      (∑ z : H, (p₃ z).toReal * f'₃ z) =
      c * ((∑ x : H, (p₁ x).toReal * h₁ x) + (∑ y : H, (p₂ y).toReal * h₂ y) +
      (∑ z : H, (p₃ z).toReal * h₃ z)) := by
    dsimp only [h₁, h₂, h₃]; simp only [mul_div_assoc', ← Finset.sum_div, ← add_div]
    field_simp [hc_pos.ne']
  rw [hscale]; exact mul_nonneg hc_pos.le hh_obj_nn

/-- **Coupling of near-uniform distributions (repaired $\ell^1$ form)**: if $p_1, p_2, p_3$ are
probability distributions on a finite additive commutative group $H$ satisfying
$\|p_1 - u_H\|_1 + \|p_2 - u_H\|_1 + \|p_3 - u_H\|_1 \le 1$, then there exists a joint coupling
$\pi \in \mathrm{PMF}(H \times H)$ with marginals $p_1, p_2$ and difference distribution $p_3$. -/
theorem exists_coupling_of_sum_l1_le_one {H : Type*} [AddCommGroup H] [Fintype H]
    {p₁ p₂ p₃ : PMF H}
    (hsum : (∑ x : H, |(p₁ x).toReal - (PMF.uniformFintype H x).toReal|) +
      (∑ x : H, |(p₂ x).toReal - (PMF.uniformFintype H x).toReal|) +
      (∑ x : H, |(p₃ x).toReal - (PMF.uniformFintype H x).toReal|) ≤ 1) :
    ∃ π : PMF (H × H),
      π.map Prod.fst = p₁ ∧ π.map Prod.snd = p₂ ∧
        π.map (fun xy ↦ xy.1 - xy.2) = p₃ := by
  classical
  let E := (H → ℝ) × (H → ℝ) × (H → ℝ)
  let δ : H → (H → ℝ) := fun t z ↦ if z = t then 1 else 0
  let F : H × H → E := fun xy ↦ (δ xy.1, δ xy.2, δ (xy.1 - xy.2))
  have hF_inj : Function.Injective F := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ by
    have h1 : δ x₁ x₁ = δ x₂ x₁ := congrFun (congrArg Prod.fst h) x₁
    have h2 : δ y₁ y₁ = δ y₂ y₁ := congrFun (congrArg (fun e : E ↦ e.2.1) h) y₁
    have hx : x₁ = x₂ := by
      dsimp only [δ] at h1; rw [ite_eq_left rfl] at h1
      by_contra hne; rw [ite_eq_right hne] at h1; norm_num at h1
    have hy : y₁ = y₂ := by
      dsimp only [δ] at h2; rw [ite_eq_left rfl] at h2
      by_contra hne; rw [ite_eq_right hne] at h2; norm_num at h2
    exact Prod.ext hx hy
  let S : Finset E := (Finset.univ : Finset (H × H)).image F
  let p : E := (fun x ↦ (p₁ x).toReal, fun y ↦ (p₂ y).toReal, fun z ↦ (p₃ z).toReal)
  have hp_mem : p ∈ convexHull ℝ (S : Set E) := by
    by_contra hp_notMem
    obtain ⟨L, u, hLp, hLC⟩ := geometric_hahn_banach_point_closed (E := E)
      (convex_convexHull ℝ (S : Set E)) (S.finite_toSet.isClosed_convexHull ℝ) hp_notMem
    let g₁ : H → ℝ := fun x ↦ L (δ x, 0, 0)
    let g₂ : H → ℝ := fun y ↦ L (0, δ y, 0)
    let g₃ : H → ℝ := fun z ↦ L (0, 0, δ z)
    have hL_eval : ∀ v : E, L v =
        (∑ x : H, v.1 x * g₁ x) + (∑ y : H, v.2.1 y * g₂ y) + (∑ z : H, v.2.2 z * g₃ z) := by
      intro ⟨v₁, v₂, v₃⟩
      have hδ_sum : ∀ f : H → ℝ, ∑ t : H, f t • δ t = f := fun f ↦ by
        ext a; rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, δ, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single a (fun t _ hta ↦ ite_eq_right (Ne.symm hta)) (by simp)]
        simp
      have hv_eq : (v₁, v₂, v₃) =
          (∑ x : H, v₁ x • ((δ x, 0, 0) : E)) + (∑ y : H, v₂ y • ((0, δ y, 0) : E)) +
          (∑ z : H, v₃ z • ((0, 0, δ z) : E)) := by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [Prod.fst_sum, hδ_sum v₁]
        · simp [Prod.snd_sum, Prod.fst_sum, hδ_sum v₂]
        · simp [Prod.snd_sum, hδ_sum v₃]
      conv_lhs => rw [hv_eq]
      simp only [map_add, map_sum, ContinuousLinearMap.map_smul, smul_eq_mul, g₁, g₂, g₃]
    let f₁ : H → ℝ := fun x ↦ g₁ x - u / 3
    let f₂ : H → ℝ := fun y ↦ g₂ y - u / 3
    let f₃ : H → ℝ := fun z ↦ g₃ z - u / 3
    have hf_nonneg : ∀ x y : H, 0 ≤ f₁ x + f₂ y + f₃ (x - y) := fun x y ↦ by
      have hmem : F (x, y) ∈ convexHull ℝ (S : Set E) := subset_convexHull ℝ (S : Set E)
        (Finset.mem_coe.2 (Finset.mem_image_of_mem F (Finset.mem_univ (x, y))))
      have hLxy := hLC (F (x, y)) hmem
      have hF_eq : F (x, y) =
          ((δ x, 0, 0) : E) + ((0, δ y, 0) : E) + ((0, 0, δ (x - y)) : E) := by
        ext a <;> simp [F]
      have hF_eval : L (F (x, y)) = g₁ x + g₂ y + g₃ (x - y) := by
        rw [hF_eq, map_add, map_add]
      dsimp only [f₁, f₂, f₃]; linarith
    have hf_neg : (∑ x : H, (p₁ x).toReal * f₁ x) + (∑ y : H, (p₂ y).toReal * f₂ y) +
        (∑ z : H, (p₃ z).toReal * f₃ z) < 0 := by
      have hp_eval := hL_eval p
      dsimp only [f₁, f₂, f₃]
      rw [sum_toReal_mul_sub_const, sum_toReal_mul_sub_const, sum_toReal_mul_sub_const]
      dsimp only [p] at hp_eval; linarith
    exact hf_neg.not_ge (hyperplane_nonneg_of_sum_l1_le_one hsum hf_nonneg)
  obtain ⟨w, hw_nn, hw_sum1, hw_eq⟩ := Finset.mem_convexHull'.1 hp_mem
  have hw_nn' : ∀ xy : H × H, 0 ≤ w (F xy) := fun xy ↦
    hw_nn (F xy) (Finset.mem_image_of_mem F (Finset.mem_univ xy))
  have hw_sum1' : ∑ xy : H × H, w (F xy) = 1 := by
    rw [← hw_sum1, ← Finset.sum_image (f := w) (g := F) fun a _ b _ hab ↦ hF_inj hab]
  let π_fn : H × H → ℝ≥0∞ := fun xy ↦ ENNReal.ofReal (w (F xy))
  have hπ_sum : ∑ xy : H × H, π_fn xy = 1 := by
    dsimp only [π_fn]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun xy _ ↦ hw_nn' xy), hw_sum1', ENNReal.ofReal_one]
  let π : PMF (H × H) := PMF.ofFintype π_fn hπ_sum
  have hπ_real : ∀ xy : H × H, (π xy).toReal = w (F xy) := fun xy ↦ by
    dsimp only [π, PMF.ofFintype_apply, π_fn]; exact ENNReal.toReal_ofReal (hw_nn' xy)
  have hcomb_eq : ∑ xy : H × H, w (F xy) • F xy = p := by
    rw [← hw_eq, ← Finset.sum_image (f := fun v ↦ w v • v) (g := F) fun a _ b _ hab ↦ hF_inj hab]
  have pmf_map_eq : ∀ (f : H × H → H) (q : PMF H) (proj : E →ₗ[ℝ] (H → ℝ))
      (_ : ∀ xy : H × H, proj (F xy) = δ (f xy)) (_ : proj p = fun x ↦ (q x).toReal),
      π.map f = q := fun f q proj hproj hp_proj ↦ by
    ext x
    rw [← ENNReal.toReal_eq_toReal_iff' ((π.map f).apply_ne_top x) (q.apply_ne_top x),
      PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun xy _ ↦ by
        split_ifs <;> simp [π.apply_ne_top]]
    calc ∑ xy : H × H, (if x = f xy then π xy else 0).toReal
        = ∑ xy : H × H, w (F xy) * δ (f xy) x := Finset.sum_congr rfl fun xy _ ↦ by
          by_cases h : x = f xy
          · subst h; simp [δ, hπ_real]
          · simp [δ, h]
      _ = (proj (∑ xy : H × H, w (F xy) • F xy)) x := by
          simp only [map_sum, LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, hproj]
      _ = (q x).toReal := by rw [hcomb_eq, hp_proj]
  exact ⟨π,
    pmf_map_eq Prod.fst p₁ (LinearMap.fst ℝ (H → ℝ) ((H → ℝ) × (H → ℝ))) (fun _ ↦ rfl) rfl,
    pmf_map_eq Prod.snd p₂ ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)) (fun _ ↦ rfl) rfl,
    pmf_map_eq (fun xy ↦ xy.1 - xy.2) p₃
      ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)) (fun _ ↦ rfl) rfl⟩

end CouplingLemma

end Papers.arxiv_2306_13403

end
