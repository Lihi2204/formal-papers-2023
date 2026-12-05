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

/-!
# From Random Variables to Sets and Behaviour Under Homomorphisms

This module formalizes the entropic triangle inequalities, the passage from finitely supported
group-valued random variables to finite sets of controlled combinatorial doubling, and the
contraction of entropic Ruzsa distance and entropic doubling under group homomorphisms from
Green–Manners–Tao, *Sumsets and entropy revisited* (`arXiv:2306.13403`, Sections 2–4).

## Main declarations

- `Papers.arxiv_2306_13403.maxEntropicRuzsaDist_bounds`: combined bounds for maximal entropic
  Ruzsa distance over all couplings (`d*_ent(X, Z) ≤ d_ent(X, Y) + d_ent(Y, Z)` and
  `d_ent(X, Y) ≤ d*_ent(X, Y) ≤ 3 d_ent(X, Y)`).
- `Papers.arxiv_2306_13403.exists_finset_entropicRuzsaDist_le`: set-extraction lemma producing a
  nonempty finite subset `S` with `log #S ≥ H(Y) - 2 h(1 - 2/C) - 4 d_ent(X, Y)` and independent
  entropic Ruzsa bound `d_ent(Z, Y) ≤ C d_ent(X, Y) + (H(Y) - H(Z)) / 2` (together with the coupled
  bound `d*_ent(Z, Y) ≤ (C + 2) d_ent(X, Y) + (H(Y) - H(Z)) / 2`) for all `S`-supported `Z`.
- `Papers.arxiv_2306_13403.exists_finset_maxEntropicRuzsaDist_and_sub_le`: full literal statement
  of the main random-variable-to-set proposition, yielding a nonempty `S : Finset G` with both
  `d*_ent(U_S, Y) ≤ (C + 2) d_ent(X, Y) + h(1 - 2/C)` and
  `log (#(S - S) / #S) ≤ (2C + 4) d_ent(X, Y) + 2 h(1 - 2/C)`.
- `Papers.arxiv_2306_13403.exists_finset_entropicRuzsaDist_le_six_mul_add_log_two`: `C = 4`
  specialization giving `d_ent(U_S, Y) ≤ 6 d_ent(X, Y) + log 2` (and the stronger `d*_ent` bound)
  together with `#(S - S) ≤ 4 exp(12 d_ent(X, Y)) #S`.
- `Papers.arxiv_2306_13403.exists_finset_entropicRuzsaDist_small`: small-distance specialization
  for `0 < ε ≤ 1 / 16` (`C = ε ^ (-1/2)`) giving explicit `O(ε^(1/2) log(1/ε))` bounds.
- `Papers.arxiv_2306_13403.entropicRuzsaDist_addMonoidHom_ge_sum`: exact fiber decomposition
  inequality for `d_ent(X₁, X₂)` over a homomorphism `π : G →+ H`.
- `Papers.arxiv_2306_13403.entropicRuzsaDist_map_addMonoidHom_le` and
  `Papers.arxiv_2306_13403.entropicDoubling_map_addMonoidHom_le`: contraction of entropic Ruzsa
  distance and entropic doubling under `π : G →+ H`.

## Source correspondence

In `main.tex` (`arXiv:2306.13403`):
- `\label{improv-ruzsa}` (Lemma 1.1, proved in Section 2 `\label{improv-sec}`):
  `maxEntropicRuzsaDist_bounds`.
- `\label{s-comp}` (Lemma 3.1): `exists_finset_entropicRuzsaDist_le`.
- `\label{sec2-prop}` (Proposition 1.2, including Equations `\label{approx-xs}` and
  `\label{s-small-doubling}` and special cases (i) and (ii)):
  `exists_finset_maxEntropicRuzsaDist_and_sub_le`,
  `exists_finset_entropicRuzsaDist_le_six_mul_add_log_two`,
  `exists_finset_entropicRuzsaDist_small`.
- `\label{projections-1}` (Proposition 1.4, proved in Section 4 `\label{section-3}`):
  `entropicRuzsaDist_addMonoidHom_ge_sum`, `entropicRuzsaDist_map_addMonoidHom_le`,
  `entropicDoubling_map_addMonoidHom_le`.

## Formalization Notes

- In Lemma 3.1 (`\label{s-comp}`, Eq. (3.2) `\label{zy-bound}`), the proof invokes Eq. (A.16) to
  bound `d*_ent(Z, Y)` on `S = {x ∈ supp(X) : D_KL(x - Y ‖ X - Y) ≤ C k}`.
  Because Eq. (A.16) requires `Z` and `Y` to be independent (whereas `d*_ent(Z, Y)` ranges over
  arbitrary couplings; see `ErrataCounterexamples.lean` and `ErrataLemma31.lean` for explicit
  counterexamples both to Eq. (A.16) and to Eq. (3.2) for `S` at `C = 4`), the proof of Lemma 3.1
  establishes Eq. (3.2) with `d_ent(Z, Y)` (and `d*_ent(Z, Y) ≤ (C + 2) k + (H(Y) - H(Z)) / 2`
  via Lemma 1.1(i)). Proposition 1.2 (`\label{sec2-prop}`, Eqs. (1.5)–(1.6)) holds verbatim as
  stated with `d*_ent(U_S, Y)` by thresholding `D_KL(x - Y ‖ X - Y)` at `(C / 2)(H(X - Y) - H(Y))`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Pointwise Combinatorics.Additive
open Finset MeasureTheory Set InformationTheory

namespace Papers.arxiv_2306_13403

section ImprovedRuzsa

variable {G : Type*} [AddCommGroup G]

/-- **Improved entropic Ruzsa triangle inequality and equivalence bounds**: for finitely supported
$G$-valued random variables $p, q, r$,
(i) $d^*_{\mathrm{ent}}(p, r) \le d_{\mathrm{ent}}(p, q) + d_{\mathrm{ent}}(q, r)$, and
(ii) $d_{\mathrm{ent}}(p, q) \le d^*_{\mathrm{ent}}(p, q) \le 3\,d_{\mathrm{ent}}(p, q)$. -/
theorem maxEntropicRuzsaDist_bounds {p q r : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) (hr : r.support.Finite) :
    maxEntropicRuzsaDist p r ≤ entropicRuzsaDist p q + entropicRuzsaDist q r ∧
      entropicRuzsaDist p q ≤ maxEntropicRuzsaDist p q ∧
      maxEntropicRuzsaDist p q ≤ 3 * entropicRuzsaDist p q :=
  ⟨maxEntropicRuzsaDist_le_add hp hq hr,
    entropicRuzsaDist_le_maxEntropicRuzsaDist hp hq,
    maxEntropicRuzsaDist_le_three_mul hp hq⟩

end ImprovedRuzsa

section RandomVariablesToSets

variable {G : Type*} [AddCommGroup G]

/-- Binary entropy of a `{false, true}`-valued indicator pushforward `p.map ind` equals
`Real.binEntropy (p.map ind true).toReal`. -/
private lemma pmfEntropy_map_bool {α : Type*} {p : PMF α} (ind : α → Bool) :
    pmfEntropy (p.map ind) = Real.binEntropy ((p.map ind) true).toReal := by
  have hsupp : (p.map ind).support ⊆ ({true, false} : Finset Bool) := fun b _ ↦ by cases b <;> simp
  have hsum1 : ((p.map ind) true).toReal + ((p.map ind) false).toReal = 1 := by
    have h1 : (p.map ind) true + (p.map ind) false = 1 := by
      rw [← (p.map ind).tsum_coe, tsum_fintype]
      rw [show (Finset.univ : Finset Bool) = {true, false} by decide,
        Finset.sum_pair (by decide : true ≠ false)]
    rw [← ENNReal.toReal_add ((p.map ind).apply_ne_top _) ((p.map ind).apply_ne_top _), h1,
      ENNReal.toReal_one]
  rw [pmfEntropy_eq_sum_finset hsupp, Finset.sum_pair (by decide : true ≠ false),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, show 1 - ((p.map ind) true).toReal =
      ((p.map ind) false).toReal by linarith]

/-- If `a` is the mass of `p` inside `S`, then `((p.map (· ∈ S)) true).toReal = a`. -/
private lemma map_mem_finset_true_toReal {α : Type*} [DecidableEq α] {p : PMF α}
    (hp : p.support.Finite) (S : Finset α) (hsub : S ⊆ hp.toFinset) :
    ((p.map (fun x ↦ decide (x ∈ S))) true).toReal = ∑ x ∈ S, (p x).toReal := by
  have hmap : (p.map (fun x ↦ decide (x ∈ S))) true = ∑ x ∈ S, p x := by
    rw [PMF.map_apply, tsum_eq_sum (s := hp.toFinset) fun x hx ↦ by
        simp [(p.apply_eq_zero_iff x).2 fun h ↦ hx (hp.mem_toFinset.2 h)]]
    have hcongr : (∑ b ∈ hp.toFinset, if true = decide (b ∈ S) then p b else 0) =
        ∑ x ∈ hp.toFinset with x ∈ S, p x := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]
    have hsub_eq : ∑ x ∈ hp.toFinset with x ∈ S, p x = ∑ x ∈ S, p x := by
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext x; simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hsub hx, hx⟩⟩
    convert hcongr.trans hsub_eq
  rw [hmap, ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x]

/-- Monotonicity bound `h(a) / a ≤ 2 h(p₀)` whenever `1 / 2 ≤ p₀ ≤ a ≤ 1`. -/
private lemma binEntropy_div_le_two_mul {p₀ a : ℝ} (hp₀ : 1 / 2 ≤ p₀) (hpa : p₀ ≤ a)
    (ha1 : a ≤ 1) :
    Real.binEntropy a / a ≤ 2 * Real.binEntropy p₀ := by
  have hp₀_pos : 0 < p₀ := by linarith
  have ha_pos : 0 < a := hp₀_pos.trans_le hpa
  have hp₀1 : p₀ ≤ 1 := hpa.trans ha1
  have hanti : Real.binEntropy a ≤ Real.binEntropy p₀ := by
    rcases hpa.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (Real.binEntropy_strictAntiOn ⟨by norm_num; linarith, hp₀1⟩
        ⟨by norm_num; linarith, ha1⟩ hlt).le
  have hnn : 0 ≤ Real.binEntropy a := Real.binEntropy_nonneg ha_pos.le ha1
  calc Real.binEntropy a / a ≤ Real.binEntropy a / (1 / 2) :=
        div_le_div_of_nonneg_left hnn (by norm_num) (hp₀.trans hpa)
    _ = 2 * Real.binEntropy a := by ring
    _ ≤ 2 * Real.binEntropy p₀ := by linarith

/-- Markov's inequality for nonnegative weights `f x ≥ 0` summing to `∑ x ∈ A, w x * f x ≤ E`:
for any threshold `T ≥ 0` and `c > 0` with `E ≤ c * T` (and `E = 0` when `T = 0`), the sublevel set
`S = {x ∈ A | f x ≤ T}` has weight `∑ x ∈ S, w x ≥ 1 - c`. -/
private lemma sum_filter_le_ge_one_sub {α : Type*} {A : Finset α}
    {w f : α → ℝ} {E T c : ℝ}
    (hw_nn : ∀ x ∈ A, 0 ≤ w x) (hw_pos : ∀ x ∈ A, 0 < w x) (hw_sum : ∑ x ∈ A, w x = 1)
    (hf_nn : ∀ x ∈ A, 0 ≤ f x) (hE : ∑ x ∈ A, w x * f x ≤ E)
    (hc : 0 < c) (hT : 0 ≤ T) (hET : E ≤ c * T) (hE0 : T = 0 → E ≤ 0) :
    1 - c ≤ ∑ x ∈ A.filter (fun x ↦ f x ≤ T), w x := by
  classical
  have hsplit : ∑ x ∈ A \ A.filter (fun x ↦ f x ≤ T), w x +
      ∑ x ∈ A.filter (fun x ↦ f x ≤ T), w x = 1 := by
    rw [Finset.sum_sdiff (Finset.filter_subset _ _), hw_sum]
  rcases hT.eq_or_lt with rfl | hT_pos
  · have hzero : ∀ x ∈ A, f x = 0 := fun x hx ↦ by
      by_contra hne
      have hpos : 0 < w x * f x := mul_pos (hw_pos x hx) ((hf_nn x hx).lt_of_ne' hne)
      have hle : w x * f x ≤ ∑ y ∈ A, w y * f y :=
        Finset.single_le_sum (fun y hy ↦ mul_nonneg (hw_nn y hy) (hf_nn y hy)) hx
      linarith [hE0 rfl]
    have hSA : A.filter (fun x ↦ f x ≤ 0) = A :=
      Finset.filter_true_of_mem fun x hx ↦ (hzero x hx).le
    rw [hSA, hw_sum]; linarith
  · have hcompl : T * ∑ x ∈ A \ A.filter (fun x ↦ f x ≤ T), w x ≤ E := by
      rw [Finset.mul_sum]
      have hsub_le : ∑ x ∈ A \ A.filter (fun x ↦ f x ≤ T), T * w x ≤
          ∑ x ∈ A \ A.filter (fun x ↦ f x ≤ T), w x * f x :=
        Finset.sum_le_sum fun x hx ↦ by
          rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hx
          have hgt : T < f x := lt_of_not_ge (hx.2 hx.1)
          nlinarith [hw_nn x hx.1]
      have hsdiff_le : ∑ x ∈ A \ A.filter (fun x ↦ f x ≤ T), w x * f x ≤
          ∑ x ∈ A, w x * f x :=
        Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset fun x hx _ ↦
          mul_nonneg (hw_nn x hx) (hf_nn x hx)
      exact hsub_le.trans (hsdiff_le.trans hE)
    have hcompl_le : ∑ x ∈ A \ A.filter (fun x ↦ f x ≤ T), w x ≤ c := by
      have h1 : T * ∑ x ∈ A \ A.filter (fun x ↦ f x ≤ T), w x ≤ T * c := by linarith
      exact le_of_mul_le_mul_left h1 hT_pos
    linarith

/-- Core conditional-entropy size estimate for a positive-probability subset `S ⊆ supp(p)`:
if `a = P(X ∈ S) > 0`, then both
`a * (H(q) - log #S) ≤ 2 d_ent(p, q) + h(a)` and
`a * (H(q) - log #S) ≤ (H(p - q) - H(p)) + h(a)`. -/
private lemma mul_pmfEntropy_sub_log_card_le {p q : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) {S : Finset G}
    (hS_sub : S ⊆ hp.toFinset) (ha_pos : 0 < ∑ x ∈ S, (p x).toReal) :
    let a := ∑ x ∈ S, (p x).toReal
    a * (pmfEntropy q - Real.log #S) ≤ 2 * entropicRuzsaDist p q + Real.binEntropy a ∧
      a * (pmfEntropy q - Real.log #S) ≤
        (pmfEntropy (p.subConv q) - pmfEntropy p) + Real.binEntropy a := by
  classical
  intro a
  let ind : G → Bool := fun x ↦ decide (x ∈ S)
  have ha_eq : ((p.map ind) true).toReal = a := map_mem_finset_true_toReal hp S hS_sub
  have h1_sum : ((p.map ind) true).toReal + ((p.map ind) false).toReal = 1 := by
    have h1 : (p.map ind) true + (p.map ind) false = 1 := by
      rw [← (p.map ind).tsum_coe, tsum_fintype]
      rw [show (Finset.univ : Finset Bool) = {true, false} by decide,
        Finset.sum_pair (by decide : true ≠ false)]
    rw [← ENNReal.toReal_add ((p.map ind).apply_ne_top _) ((p.map ind).apply_ne_top _), h1,
      ENNReal.toReal_one]
  have hfalse_eq : ((p.map ind) false).toReal = 1 - a := by linarith
  have htrue_ne : p.map ind true ≠ 0 := fun h0 ↦ by simp [h0] at ha_eq; linarith
  have hgroupX := pmfEntropy_grouping hp ind (s := ({true, false} : Finset Bool))
    (fun b _ ↦ by cases b <;> simp)
  rw [Finset.sum_pair (by decide : true ≠ false), pmfEntropy_map_bool ind, ha_eq,
    dite_eq_left htrue_ne] at hgroupX
  have hsupp_true : (p.fiberCond ind true htrue_ne).support ⊆ (S : Set G) := by
    intro x hx; rw [PMF.support_fiberCond] at hx
    simpa [ind] using hx.1
  have hH_true_le : pmfEntropy (p.fiberCond ind true htrue_ne) ≤ Real.log #S :=
    pmfEntropy_le_log_card hsupp_true
  let π := p.prod q
  have hπ : π.support.Finite := by rw [PMF.support_prod]; exact hp.prod hq
  let pairMap : G × G → G × Bool := fun xy ↦ (xy.1 - xy.2, ind xy.1)
  have hpair_fin : (π.map pairMap).support.Finite := by rw [PMF.support_map]; exact hπ.image pairMap
  have hsubadd := pmfEntropy_le_add_map_fst_snd (π := π.map pairMap) hpair_fin
  have hpair_fst : (π.map pairMap).map Prod.fst = p.subConv q := by rw [PMF.map_comp]; rfl
  have hpair_snd : (π.map pairMap).map Prod.snd = p.map ind := by
    rw [PMF.map_comp]
    have hcomp : Prod.snd ∘ pairMap = ind ∘ Prod.fst := rfl
    rw [hcomp, ← PMF.map_comp, PMF.prod_map_fst]
  have hgroupPair := pmfEntropy_grouping hpair_fin Prod.snd (s := ({true, false} : Finset Bool))
    (fun b _ ↦ by cases b <;> simp)
  rw [Finset.sum_pair (by decide : true ≠ false)] at hgroupPair
  have hfiber_ident : ∀ (b : Bool) (hb : p.map ind b ≠ 0),
      have hb' : (π.map pairMap).map Prod.snd b ≠ 0 := by rwa [hpair_snd]
      pmfEntropy ((π.map pairMap).fiberCond Prod.snd b hb') =
        pmfEntropy ((p.fiberCond ind b hb).subConv q) := fun b hb ↦ by
    intro hb'
    have hinj : Set.InjOn Prod.fst ((π.map pairMap).fiberCond Prod.snd b hb').support := by
      rintro ⟨z₁, b₁⟩ h₁ ⟨z₂, b₂⟩ h₂ (hz : z₁ = z₂)
      rw [PMF.support_fiberCond] at h₁ h₂
      have hb₁ : b₁ = b := h₁.1
      have hb₂ : b₂ = b := h₂.1
      subst hz hb₁ hb₂; rfl
    rw [← pmfEntropy_map_of_injOn hinj]
    congr 1
    ext z
    rw [PMF.map_apply, tsum_eq_single (z, b) fun ⟨z', b'⟩ hne ↦ by
      by_cases hbb : b' = b
      · subst hbb; simp [show z ≠ z' from fun h ↦ hne (by subst h; rfl)]
      · by_cases hzz : z = z'
        · subst hzz; simp [PMF.fiberCond_apply, Set.mem_preimage, hbb]
        · simp [hzz]]
    simp only [ite_true, PMF.fiberCond_apply, hpair_snd, Set.mem_preimage, Set.mem_singleton_iff,
      Set.indicator_of_mem]
    rw [PMF.subConv_apply, PMF.map_apply]
    have hprod_sum : (∑' a : G × G, if (z, b) = pairMap a then π a else 0) =
        ∑' x : G, ((ind ⁻¹' {b}).indicator p x) * q (x - z) := by
      rw [_root_.tsum_prod']
      refine tsum_congr fun x ↦ ?_
      rw [tsum_eq_single (x - z) fun y hy ↦ by
        simp [pairMap, show z ≠ x - y from fun h ↦ hy (by rw [h, sub_sub_cancel])]]
      by_cases hxb : ind x = b
      · rw [ite_eq_left (by simp [pairMap, hxb]), Set.indicator_of_mem hxb]; rfl
      · rw [ite_eq_right (fun h ↦ by injection h with _ hb_eq; exact hxb hb_eq.symm),
          Set.indicator_of_notMem hxb, zero_mul]
    have hinv : (∑' a : G × G, if (z, b) = pairMap a then π a else 0) * ((p.map ind) b)⁻¹ =
        (∑' x : G, ((ind ⁻¹' {b}).indicator p x) * q (x - z)) * ((p.map ind) b)⁻¹ :=
      congrArg (· * ((p.map ind) b)⁻¹) hprod_sum
    have hinv' : (∑' a : G × G, if (z, b) = pairMap a then π a else 0) * ((p.map ind) b)⁻¹ =
        ∑' x : G, ((ind ⁻¹' {b}).indicator p x) * q (x - z) * ((p.map ind) b)⁻¹ := by
      rw [hinv, ← ENNReal.tsum_mul_right]
    have hfin : (∑' x : G, ((ind ⁻¹' {b}).indicator p x) * q (x - z) * ((p.map ind) b)⁻¹) =
        ∑' x : G, (p.fiberCond ind b hb) x * q (x - z) :=
      tsum_congr fun x ↦ by rw [PMF.fiberCond_apply, mul_right_comm]
    convert hinv'.trans hfin
  have htrue_ne' : (π.map pairMap).map Prod.snd true ≠ 0 := by rwa [hpair_snd]
  have htrue_term :
      (if hb : (π.map pairMap).map Prod.snd true ≠ 0 then
        ((π.map pairMap).map Prod.snd true).toReal *
          pmfEntropy ((π.map pairMap).fiberCond Prod.snd true hb)
      else 0) = a * pmfEntropy ((p.fiberCond ind true htrue_ne).subConv q) := by
    rw [dite_eq_left htrue_ne', hfiber_ident true htrue_ne, hpair_snd, ha_eq]
  have hcond_le :
      (if hb : (π.map pairMap).map Prod.snd true ≠ 0 then
        ((π.map pairMap).map Prod.snd true).toReal *
          pmfEntropy ((π.map pairMap).fiberCond Prod.snd true hb)
      else 0) +
      (if hb : (π.map pairMap).map Prod.snd false ≠ 0 then
        ((π.map pairMap).map Prod.snd false).toReal *
          pmfEntropy ((π.map pairMap).fiberCond Prod.snd false hb)
      else 0) ≤ pmfEntropy (p.subConv q) := by
    have hsum_le : pmfEntropy ((π.map pairMap).map Prod.snd) +
        ((if hb : (π.map pairMap).map Prod.snd true ≠ 0 then
          ((π.map pairMap).map Prod.snd true).toReal *
            pmfEntropy ((π.map pairMap).fiberCond Prod.snd true hb)
        else 0) +
        (if hb : (π.map pairMap).map Prod.snd false ≠ 0 then
          ((π.map pairMap).map Prod.snd false).toReal *
            pmfEntropy ((π.map pairMap).fiberCond Prod.snd false hb)
        else 0)) ≤
        pmfEntropy (p.subConv q) + pmfEntropy ((π.map pairMap).map Prod.snd) := by
      rw [← hgroupPair, ← hpair_fst]; exact hsubadd
    linarith
  have hfib_true_fin : (p.fiberCond ind true htrue_ne).support.Finite :=
    hp.subset fun x hx ↦ (by rw [PMF.support_fiberCond] at hx; exact hx.2)
  have hH_true_sub_ge : pmfEntropy q ≤ pmfEntropy ((p.fiberCond ind true htrue_ne).subConv q) :=
    pmfEntropy_le_pmfEntropy_subConv_right hfib_true_fin hq
  by_cases hfalse_ne : p.map ind false ≠ 0
  · have hfalse_ne' : (π.map pairMap).map Prod.snd false ≠ 0 := by rwa [hpair_snd]
    have hfalse_term :
        (if hb : (π.map pairMap).map Prod.snd false ≠ 0 then
          ((π.map pairMap).map Prod.snd false).toReal *
            pmfEntropy ((π.map pairMap).fiberCond Prod.snd false hb)
        else 0) = (1 - a) * pmfEntropy ((p.fiberCond ind false hfalse_ne).subConv q) := by
      rw [dite_eq_left hfalse_ne', hfiber_ident false hfalse_ne, hpair_snd, hfalse_eq]
    rw [htrue_term, hfalse_term] at hcond_le
    rw [dite_eq_left hfalse_ne, hfalse_eq] at hgroupX
    have hfib_false_fin : (p.fiberCond ind false hfalse_ne).support.Finite :=
      hp.subset fun x hx ↦ (by rw [PMF.support_fiberCond] at hx; exact hx.2)
    have hfalse_ge_Y : pmfEntropy q ≤ pmfEntropy ((p.fiberCond ind false hfalse_ne).subConv q) :=
      pmfEntropy_le_pmfEntropy_subConv_right hfib_false_fin hq
    have hfalse_ge_X : pmfEntropy (p.fiberCond ind false hfalse_ne) ≤
        pmfEntropy ((p.fiberCond ind false hfalse_ne).subConv q) :=
      pmfEntropy_le_pmfEntropy_subConv_left hfib_false_fin hq
    have h1ma_nn : 0 ≤ 1 - a := by rw [← hfalse_eq]; exact ENNReal.toReal_nonneg
    constructor
    · rw [entropicRuzsaDist_def]; nlinarith
    · nlinarith
  · have hfalse_ne' : ¬ ((π.map pairMap).map Prod.snd false ≠ 0) := by rwa [hpair_snd]
    rw [htrue_term, dite_eq_right hfalse_ne'] at hcond_le
    rw [dite_eq_right hfalse_ne] at hgroupX
    have ha_eq_one : a = 1 := by
      have hf0 : ((p.map ind) false).toReal = 0 := by
        push Not at hfalse_ne; simp [hfalse_ne]
      linarith
    rw [ha_eq_one] at hgroupX hcond_le ⊢
    constructor
    · rw [entropicRuzsaDist_def]; linarith [pmfEntropy_le_pmfEntropy_subConv_left hp hq]
    · linarith

/-- Given any threshold `T ≥ 0` on `S = {x ∈ supp(p) : D_KL(x - q ‖ p - q) ≤ T}`, every `z : PMF G`
supported on `S` satisfies `d_ent(z, q) ≤ T + (H(q) - H(z)) / 2`. -/
private lemma entropicRuzsaDist_le_of_support_subset_kl_filter
    {p q z : PMF G} (hp : p.support.Finite) (hq : q.support.Finite) {T : ℝ}
    (hz : z.support ⊆ ↑(hp.toFinset.filter
      fun x ↦ pmfKLDiv (q.map (x - ·)) (p.subConv q) ≤ T)) :
    entropicRuzsaDist z q ≤ T + (pmfEntropy q - pmfEntropy z) / 2 := by
  let S := hp.toFinset.filter fun x ↦ pmfKLDiv (q.map (x - ·)) (p.subConv q) ≤ T
  have hz_fin : z.support.Finite := S.finite_toSet.subset hz
  have hdom : (z.subConv q).support ⊆ (p.subConv q).support := by
    rw [PMF.support_subConv, PMF.support_subConv]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hp.mem_toFinset.1 (Finset.filter_subset _ _ (hz hx)), y, hy, rfl⟩
  have hgibbs := pmfEntropy_subConv_sub_le_sum_mul_pmfKLDiv hz_fin hq hdom
  have hsum_le : ∑ x ∈ hz_fin.toFinset, (z x).toReal * pmfKLDiv (q.map (x - ·)) (p.subConv q) ≤
      T := by
    calc ∑ x ∈ hz_fin.toFinset, (z x).toReal * pmfKLDiv (q.map (x - ·)) (p.subConv q)
        ≤ ∑ x ∈ hz_fin.toFinset, (z x).toReal * T := Finset.sum_le_sum fun x hx ↦ by
          have hxS : x ∈ S := hz (hz_fin.mem_toFinset.1 hx)
          exact mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hxS).2 ENNReal.toReal_nonneg
      _ = (∑ x ∈ hz_fin.toFinset, (z x).toReal) * T := (Finset.sum_mul ..).symm
      _ = T := by
          have h1 : ∑ x ∈ hz_fin.toFinset, z x = 1 := by
            rw [← z.tsum_coe]
            exact (tsum_eq_sum fun x hx ↦ (z.apply_eq_zero_iff x).2
              fun h ↦ hx (hz_fin.mem_toFinset.2 h)).symm
          rw [← ENNReal.toReal_sum fun x _ ↦ z.apply_ne_top x, h1, ENNReal.toReal_one, one_mul]
  rw [entropicRuzsaDist_def]
  linarith

/-- Uniform-difference coupling on a nonempty finset `S`: there exist finitely supported `z₁, z₂`
with `z₁.support ⊆ S`, `z₂.support ⊆ S`, and a coupling `π` of `(z₁, z₂)` whose difference
`π.map (fun xy ↦ xy.1 - xy.2)` is `PMF.uniformFinset (S - S) (hS.sub hS)`. -/
private lemma exists_coupling_uniformFinset_sub [DecidableEq G] {S : Finset G} (hS : S.Nonempty) :
    ∃ (π : PMF (G × G)), (π.map Prod.fst).support ⊆ (S : Set G) ∧
      (π.map Prod.snd).support ⊆ (S : Set G) ∧
      π.map (fun xy ↦ xy.1 - xy.2) = PMF.uniformFinset (S - S) (hS.sub hS) := by
  let D : Finset G := S - S
  have hD : D.Nonempty := hS.sub hS
  let fiber (d : G) : Finset (G × G) := (S ×ˢ S).filter fun xy ↦ xy.1 - xy.2 = d
  have hfib_ne : ∀ d ∈ D, (fiber d).Nonempty := fun d hd ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.1 hd
    exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩⟩
  let w : G × G → ℝ≥0∞ := fun xy ↦
    if xy ∈ S ×ˢ S then (#D : ℝ≥0∞)⁻¹ * (#(fiber (xy.1 - xy.2)) : ℝ≥0∞)⁻¹ else 0
  have hw_out : ∀ xy ∉ S ×ˢ S, w xy = 0 := fun xy hxy ↦ ite_eq_right (fun h ↦ (hxy h).elim)
  have hw_in : ∀ xy ∈ S ×ˢ S, w xy = (#D : ℝ≥0∞)⁻¹ * (#(fiber (xy.1 - xy.2)) : ℝ≥0∞)⁻¹ :=
    fun xy hxy ↦ ite_eq_left hxy
  have hw_sum : ∑ xy ∈ S ×ˢ S, w xy = 1 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun xy : G × G ↦ xy.1 - xy.2) (t := D)
      fun xy hxy ↦ Finset.sub_mem_sub (Finset.mem_product.1 hxy).1 (Finset.mem_product.1 hxy).2]
    have hd_each : ∀ d ∈ D, (∑ xy ∈ fiber d, w xy) = (#D : ℝ≥0∞)⁻¹ := fun d hd ↦ by
      have hcongr : ∑ xy ∈ fiber d, w xy =
          ∑ _xy ∈ fiber d, (#D : ℝ≥0∞)⁻¹ * (#(fiber d) : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun xy hxy ↦ by
          rcases Finset.mem_filter.1 hxy with ⟨hprod, hdiff⟩
          rw [hw_in xy hprod, hdiff]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_right_comm,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (hfib_ne d hd).card_pos.ne')
          (ENNReal.natCast_ne_top _), one_mul]
    rw [Finset.sum_congr rfl hd_each, Finset.sum_const, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hD.card_pos.ne') (ENNReal.natCast_ne_top _)]
  let π : PMF (G × G) := PMF.ofFinset w (S ×ˢ S) hw_sum hw_out
  have hπ_apply : ∀ xy, π xy = w xy := fun _ ↦ rfl
  have hπ_supp : π.support ⊆ ((S ×ˢ S : Finset (G × G)) : Set (G × G)) := by
    intro xy hxy
    rw [PMF.mem_support_iff, hπ_apply] at hxy
    by_contra hnot
    exact hxy (hw_out xy (Finset.mem_coe.not.1 hnot))
  refine ⟨π, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨x', y'⟩, hxy, rfl⟩ := (PMF.mem_support_map_iff Prod.fst π x).1 hx
    exact (Finset.mem_product.1 (hπ_supp hxy)).1
  · intro y hy
    obtain ⟨⟨x', y'⟩, hxy, rfl⟩ := (PMF.mem_support_map_iff Prod.snd π y).1 hy
    exact (Finset.mem_product.1 (hπ_supp hxy)).2
  · ext d
    rw [PMF.map_apply, tsum_eq_sum (s := S ×ˢ S) fun xy hxy ↦ by
      rw [hπ_apply, hw_out xy hxy, ite_self]]
    by_cases hd : d ∈ D
    · rw [PMF.uniformFinset_apply_of_mem hD hd]
      have hfil : (∑ b ∈ S ×ˢ S, if d = b.1 - b.2 then π b else 0) =
          ∑ xy ∈ fiber d, (#D : ℝ≥0∞)⁻¹ * (#(fiber d) : ℝ≥0∞)⁻¹ := by
        have hstep1 : (∑ b ∈ S ×ˢ S, if d = b.1 - b.2 then π b else 0) =
            ∑ xy ∈ (S ×ˢ S).filter (fun xy ↦ d = xy.1 - xy.2), π xy := by
          rw [Finset.sum_filter]
        have hstep2 : ∑ xy ∈ (S ×ˢ S).filter (fun xy ↦ d = xy.1 - xy.2), π xy =
            ∑ xy ∈ fiber d, (#D : ℝ≥0∞)⁻¹ * (#(fiber d) : ℝ≥0∞)⁻¹ := by
          have heq : (S ×ˢ S).filter (fun xy ↦ d = xy.1 - xy.2) = fiber d := by
            ext xy; simp [fiber, eq_comm]
          rw [heq]
          refine Finset.sum_congr rfl fun xy hxy ↦ ?_
          rcases Finset.mem_filter.1 hxy with ⟨hprod, hdiff⟩
          rw [hπ_apply, hw_in xy hprod, hdiff]
        exact hstep1.trans hstep2
      have hprod_const : (∑ xy ∈ fiber d, (#D : ℝ≥0∞)⁻¹ * (#(fiber d) : ℝ≥0∞)⁻¹) =
          (#D : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_right_comm,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (hfib_ne d hd).card_pos.ne')
            (ENNReal.natCast_ne_top _), one_mul]
      convert hfil.trans hprod_const
    · rw [PMF.uniformFinset_apply_of_notMem hD hd]
      refine Finset.sum_eq_zero fun xy hxy ↦ ?_
      have hmem : xy.1 - xy.2 ∈ D :=
        Finset.sub_mem_sub (Finset.mem_product.1 hxy).1 (Finset.mem_product.1 hxy).2
      have hne : d ≠ xy.1 - xy.2 := fun h ↦ hd (h ▸ hmem)
      simp [hne]

/-- **Random-variable-to-set extraction lemma**: for any real parameter $C \ge 4$ and finitely
supported $G$-valued random variables $p, q$, there exists a nonempty finite subset $S \subseteq G$
with
$$\log |S| \ge H(q) - 2\,h\!\left(1 - \frac{2}{C}\right) - 4\,d_{\mathrm{ent}}(p, q)$$
such that every $S$-supported random variable $z$ satisfies
$$d_{\mathrm{ent}}(z, q) \le C\,d_{\mathrm{ent}}(p, q) + \frac{1}{2}\bigl(H(q) - H(z)\bigr)$$
and
$$d^*_{\mathrm{ent}}(z, q) \le
  (C + 2)\,d_{\mathrm{ent}}(p, q) + \frac{1}{2}\bigl(H(q) - H(z)\bigr).$$ -/
theorem exists_finset_entropicRuzsaDist_le {C : ℝ} (hC : 4 ≤ C) {p q : PMF G}
    (hp : p.support.Finite) (hq : q.support.Finite) :
    ∃ S : Finset G, S.Nonempty ∧
      pmfEntropy q - 2 * Real.binEntropy (1 - 2 / C) - 4 * entropicRuzsaDist p q ≤
        Real.log #S ∧
      ∀ z : PMF G, z.support ⊆ (S : Set G) →
        entropicRuzsaDist z q ≤ C * entropicRuzsaDist p q + (pmfEntropy q - pmfEntropy z) / 2 ∧
          maxEntropicRuzsaDist z q ≤
            (C + 2) * entropicRuzsaDist p q + (pmfEntropy q - pmfEntropy z) / 2 := by
  classical
  let k := entropicRuzsaDist p q
  have hk_nn : 0 ≤ k := entropicRuzsaDist_nonneg hp hq
  have hC_pos : 0 < C := by linarith
  let S := hp.toFinset.filter fun x ↦ pmfKLDiv (q.map (x - ·)) (p.subConv q) ≤ C * k
  have hexp_eq := pmfEntropy_subConv_sub_eq_sum_mul_pmfKLDiv hp hq
  have hexp_le : ∑ x ∈ hp.toFinset, (p x).toReal * pmfKLDiv (q.map (x - ·)) (p.subConv q) ≤
      2 * k := by
    rw [← hexp_eq]
    have habs := abs_pmfEntropy_sub_le_two_mul_entropicRuzsaDist hp hq
    rw [abs_le] at habs
    have hdef : k = pmfEntropy (p.subConv q) - (pmfEntropy p + pmfEntropy q) / 2 := rfl
    have habs_k : pmfEntropy p - pmfEntropy q ≤ 2 * k := habs.2
    linarith
  have hw_sum : ∑ x ∈ hp.toFinset, (p x).toReal = 1 := by
    have h1 : ∑ x ∈ hp.toFinset, p x = 1 := by
      rw [← p.tsum_coe]
      exact (tsum_eq_sum fun x hx ↦ (p.apply_eq_zero_iff x).2
        fun h ↦ hx (hp.mem_toFinset.2 h)).symm
    rw [← ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x, h1, ENNReal.toReal_one]
  have ha_ge : 1 - 2 / C ≤ ∑ x ∈ S, (p x).toReal :=
    sum_filter_le_ge_one_sub
      (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun x hx ↦ ENNReal.toReal_pos ((p.mem_support_iff x).1 (hp.mem_toFinset.1 hx))
        (p.apply_ne_top x))
      hw_sum
      (fun x _ ↦ pmfKLDiv_nonneg _ _)
      hexp_le
      (div_pos (by norm_num) hC_pos)
      (mul_nonneg hC_pos.le hk_nn)
      (by have : (2 / C) * (C * k) = 2 * k := by field_simp
          linarith)
      (fun h0 ↦ by
        rcases mul_eq_zero.1 h0 with hC0 | hk0
        · linarith
        · linarith)
  have hp₀_half : 1 / 2 ≤ 1 - 2 / C := by
    have : 2 / C ≤ 1 / 2 := by rw [div_le_div_iff₀ hC_pos (by norm_num)]; linarith
    linarith
  have ha_pos : 0 < ∑ x ∈ S, (p x).toReal := by linarith
  have hS_ne : S.Nonempty := Finset.nonempty_of_ne_empty fun hemp ↦ by simp [hemp] at ha_pos
  have ha_le1 : ∑ x ∈ S, (p x).toReal ≤ 1 := by
    rw [← hw_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ ENNReal.toReal_nonneg
  have hsize := (mul_pmfEntropy_sub_log_card_le hp hq (Finset.filter_subset _ _) ha_pos).1
  have hdiv : pmfEntropy q - Real.log #S ≤
      (2 * k + Real.binEntropy (∑ x ∈ S, (p x).toReal)) / (∑ x ∈ S, (p x).toReal) := by
    rw [le_div_iff₀ ha_pos, mul_comm]; exact hsize
  have h2k_div : 2 * k / (∑ x ∈ S, (p x).toReal) ≤ 4 * k := by
    calc 2 * k / (∑ x ∈ S, (p x).toReal) ≤ 2 * k / (1 / 2) :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) (hp₀_half.trans ha_ge)
      _ = 4 * k := by ring
  have hbin_div := binEntropy_div_le_two_mul hp₀_half ha_ge ha_le1
  have hlogS : pmfEntropy q - 2 * Real.binEntropy (1 - 2 / C) - 4 * k ≤ Real.log #S := by
    rw [add_div] at hdiv; linarith
  refine ⟨S, hS_ne, hlogS, fun z hz ↦ ?_⟩
  have hdent : entropicRuzsaDist z q ≤ C * k + (pmfEntropy q - pmfEntropy z) / 2 :=
    entropicRuzsaDist_le_of_support_subset_kl_filter hp hq hz
  have hz_fin : z.support.Finite := S.finite_toSet.subset hz
  have hkY_le : entropicRuzsaDist q q ≤ 2 * k := by
    have htri := entropicRuzsaDist_triangle hq hp hq
    rw [entropicRuzsaDist_comm q p] at htri; linarith
  have hdstar : maxEntropicRuzsaDist z q ≤ (C + 2) * k + (pmfEntropy q - pmfEntropy z) / 2 := by
    have h1 := maxEntropicRuzsaDist_le_add hz_fin hq hq
    linarith
  exact ⟨hdent, hdstar⟩

/-- **From random variables to sets**: for every real parameter $C \ge 4$ and finitely supported
$G$-valued random variables $p, q$, there exists a nonempty finite subset $S \subseteq G$ such that
$$d^*_{\mathrm{ent}}(U_S, q) \le (C + 2)\,d_{\mathrm{ent}}(p, q) + h\!\left(1 - \frac{2}{C}\right)$$
and
$$\log \frac{|S - S|}{|S|} \le
  (2C + 4)\,d_{\mathrm{ent}}(p, q) + 2\,h\!\left(1 - \frac{2}{C}\right).$$ -/
theorem exists_finset_maxEntropicRuzsaDist_and_sub_le [DecidableEq G] {C : ℝ} (hC : 4 ≤ C)
    {p q : PMF G} (hp : p.support.Finite) (hq : q.support.Finite) :
    ∃ (S : Finset G) (hS : S.Nonempty),
      maxEntropicRuzsaDist (PMF.uniformFinset S hS) q ≤
        (C + 2) * entropicRuzsaDist p q + Real.binEntropy (1 - 2 / C) ∧
      Real.log ((#(S - S) : ℝ) / (#S : ℝ)) ≤
        (2 * C + 4) * entropicRuzsaDist p q + 2 * Real.binEntropy (1 - 2 / C) := by
  let k := entropicRuzsaDist p q
  let α := pmfEntropy (p.subConv q) - pmfEntropy q
  let δ := (pmfEntropy p - pmfEntropy q) / 2
  have hk_nn : 0 ≤ k := entropicRuzsaDist_nonneg hp hq
  have hα_nn : 0 ≤ α := sub_nonneg.mpr (pmfEntropy_le_pmfEntropy_subConv_right hp hq)
  have hα_eq : α = k + δ := by dsimp [α, k, δ]; rw [entropicRuzsaDist_def]; ring
  have hsub_X : pmfEntropy (p.subConv q) - pmfEntropy p = k - δ := by
    dsimp [k, δ]; rw [entropicRuzsaDist_def]; ring
  have hδ_le : δ ≤ k := by
    have habs := abs_pmfEntropy_sub_le_two_mul_entropicRuzsaDist hp hq
    rw [abs_le] at habs; dsimp [δ, k]; linarith
  have hC_pos : 0 < C := by linarith
  let T := (C / 2) * α
  have hT_nn : 0 ≤ T := mul_nonneg (by positivity) hα_nn
  let S := hp.toFinset.filter fun x ↦ pmfKLDiv (q.map (x - ·)) (p.subConv q) ≤ T
  have hexp_eq := pmfEntropy_subConv_sub_eq_sum_mul_pmfKLDiv hp hq
  have hw_sum : ∑ x ∈ hp.toFinset, (p x).toReal = 1 := by
    have h1 : ∑ x ∈ hp.toFinset, p x = 1 := by
      rw [← p.tsum_coe]
      exact (tsum_eq_sum fun x hx ↦ (p.apply_eq_zero_iff x).2
        fun h ↦ hx (hp.mem_toFinset.2 h)).symm
    rw [← ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x, h1, ENNReal.toReal_one]
  have ha_ge : 1 - 2 / C ≤ ∑ x ∈ S, (p x).toReal :=
    sum_filter_le_ge_one_sub
      (fun _ _ ↦ ENNReal.toReal_nonneg)
      (fun x hx ↦ ENNReal.toReal_pos ((p.mem_support_iff x).1 (hp.mem_toFinset.1 hx))
        (p.apply_ne_top x))
      hw_sum
      (fun x _ ↦ pmfKLDiv_nonneg _ _)
      hexp_eq.symm.le
      (div_pos (by norm_num) hC_pos)
      hT_nn
      (by have : (2 / C) * T = α := by dsimp [T]; field_simp
          linarith)
      (fun hT0 ↦ by
        dsimp [T] at hT0
        rcases mul_eq_zero.1 hT0 with hC0 | hα0
        · linarith
        · linarith)
  have hp₀_half : 1 / 2 ≤ 1 - 2 / C := by
    have : 2 / C ≤ 1 / 2 := by rw [div_le_div_iff₀ hC_pos (by norm_num)]; linarith
    linarith
  have ha_pos : 0 < ∑ x ∈ S, (p x).toReal := by linarith
  have hS : S.Nonempty := Finset.nonempty_of_ne_empty fun hemp ↦ by simp [hemp] at ha_pos
  have ha_le1 : ∑ x ∈ S, (p x).toReal ≤ 1 := by
    rw [← hw_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ ENNReal.toReal_nonneg
  have hsizeB := (mul_pmfEntropy_sub_log_card_le hp hq (Finset.filter_subset _ _) ha_pos).2
  rw [hsub_X] at hsizeB
  have hdivB : pmfEntropy q - Real.log #S ≤
      ((k - δ) + Real.binEntropy (∑ x ∈ S, (p x).toReal)) / (∑ x ∈ S, (p x).toReal) := by
    rw [le_div_iff₀ ha_pos, mul_comm]; exact hsizeB
  have hkd_div : (k - δ) / (∑ x ∈ S, (p x).toReal) ≤ 2 * (k - δ) := by
    calc (k - δ) / (∑ x ∈ S, (p x).toReal) ≤ (k - δ) / (1 / 2) :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) (hp₀_half.trans ha_ge)
      _ = 2 * (k - δ) := by ring
  have hbin_div := binEntropy_div_le_two_mul hp₀_half ha_ge ha_le1
  have hHY_sub_logS : pmfEntropy q - Real.log #S ≤
      2 * (k - δ) + 2 * Real.binEntropy (1 - 2 / C) := by
    rw [add_div] at hdivB; linarith
  refine ⟨S, hS, ?_, ?_⟩
  · let uS := PMF.uniformFinset S hS
    have huS_fin : uS.support.Finite := PMF.finite_support_uniformFinset S hS
    have hdent_uS : entropicRuzsaDist uS q ≤ T + (pmfEntropy q - Real.log #S) / 2 := by
      have huS_supp : uS.support ⊆ (S : Set G) := by simp [uS]
      have h := entropicRuzsaDist_le_of_support_subset_kl_filter hp hq huS_supp
      rwa [pmfEntropy_uniformFinset S hS] at h
    have hkY_le : entropicRuzsaDist q q ≤ 2 * k := by
      have htri := entropicRuzsaDist_triangle hq hp hq
      rw [entropicRuzsaDist_comm q p] at htri; linarith
    have hdstar_uS := maxEntropicRuzsaDist_le_add huS_fin hq hq
    have halg : (C / 2) * (k + δ) + 2 * k + (k - δ) ≤ (C + 2) * k := by
      have hCm : 0 ≤ C / 2 - 1 := by linarith
      have : (C / 2 - 1) * δ ≤ (C / 2 - 1) * k := mul_le_mul_of_nonneg_left hδ_le hCm
      linarith
    dsimp [T] at hdent_uS
    rw [hα_eq] at hdent_uS
    linarith
  · obtain ⟨π, h1, h2, hdiff⟩ := exists_coupling_uniformFinset_sub hS
    let z₁ := π.map Prod.fst
    let z₂ := π.map Prod.snd
    have hz₁_fin : z₁.support.Finite := S.finite_toSet.subset h1
    have hz₂_fin : z₂.support.Finite := S.finite_toSet.subset h2
    have hzz_coup := coupling_sub_le_maxEntropicRuzsaDist hz₁_fin hz₂_fin (π := π) rfl rfl
    have hzz_tri := maxEntropicRuzsaDist_le_add hz₁_fin hq hz₂_fin
    have hz₁_bound := entropicRuzsaDist_le_of_support_subset_kl_filter hp hq h1
    have hz₂_bound := entropicRuzsaDist_le_of_support_subset_kl_filter hp hq h2
    rw [entropicRuzsaDist_comm q z₂] at hzz_tri
    rw [hdiff, pmfEntropy_uniformFinset (S - S) (hS.sub hS)] at hzz_coup
    have hlog_SS : Real.log #(S - S) ≤ 2 * T + pmfEntropy q := by linarith
    have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
    have hSS_pos : (0 : ℝ) < #(S - S) := Nat.cast_pos.mpr (hS.sub hS).card_pos
    rw [Real.log_div hSS_pos.ne' hS_pos.ne']
    have halg2 : C * (k + δ) + 2 * (k - δ) ≤ (2 * C + 4) * k := by
      have hCm : 0 ≤ C - 2 := by linarith
      have : (C - 2) * δ ≤ (C - 2) * k := mul_le_mul_of_nonneg_left hδ_le hCm
      linarith
    dsimp [T] at hlog_SS
    rw [hα_eq] at hlog_SS
    linarith

/-- **Special case (i) ($C = 4$)**: for any finitely supported $G$-valued random variables $p, q$,
there exists a nonempty finite subset $S \subseteq G$ satisfying
$$d_{\mathrm{ent}}(U_S, q) \le d^*_{\mathrm{ent}}(U_S, q) \le 6\,d_{\mathrm{ent}}(p, q) + \log 2$$
and
$$|S - S| \le 4\,e^{12\,d_{\mathrm{ent}}(p, q)}\,|S|.$$ -/
theorem exists_finset_entropicRuzsaDist_le_six_mul_add_log_two [DecidableEq G]
    {p q : PMF G} (hp : p.support.Finite) (hq : q.support.Finite) :
    ∃ (S : Finset G) (hS : S.Nonempty),
      entropicRuzsaDist (PMF.uniformFinset S hS) q ≤
        6 * entropicRuzsaDist p q + Real.log 2 ∧
      maxEntropicRuzsaDist (PMF.uniformFinset S hS) q ≤
        6 * entropicRuzsaDist p q + Real.log 2 ∧
      (#(S - S) : ℝ) ≤ 4 * Real.exp (12 * entropicRuzsaDist p q) * (#S : ℝ) := by
  obtain ⟨S, hS, hdstar, hlog⟩ :=
    exists_finset_maxEntropicRuzsaDist_and_sub_le (C := 4) le_rfl hp hq
  have hbin4 : Real.binEntropy (1 - 2 / (4 : ℝ)) = Real.log 2 := by
    rw [show (1 : ℝ) - 2 / 4 = 2⁻¹ by norm_num, Real.binEntropy_two_inv]
  rw [hbin4] at hdstar hlog
  have hdstar' : maxEntropicRuzsaDist (PMF.uniformFinset S hS) q ≤
      6 * entropicRuzsaDist p q + Real.log 2 := by linarith
  have hdent' : entropicRuzsaDist (PMF.uniformFinset S hS) q ≤
      6 * entropicRuzsaDist p q + Real.log 2 :=
    (entropicRuzsaDist_le_maxEntropicRuzsaDist (PMF.finite_support_uniformFinset S hS) hq).trans
      hdstar'
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hSS_pos : (0 : ℝ) < #(S - S) := Nat.cast_pos.mpr (hS.sub hS).card_pos
  have hexp : (#(S - S) : ℝ) / (#S : ℝ) ≤ 4 * Real.exp (12 * entropicRuzsaDist p q) := by
    have hlog' : Real.log ((#(S - S) : ℝ) / (#S : ℝ)) ≤
        12 * entropicRuzsaDist p q + 2 * Real.log 2 := by linarith
    calc (#(S - S) : ℝ) / (#S : ℝ)
        = Real.exp (Real.log ((#(S - S) : ℝ) / (#S : ℝ))) :=
          (Real.exp_log (div_pos hSS_pos hS_pos)).symm
      _ ≤ Real.exp (12 * entropicRuzsaDist p q + 2 * Real.log 2) := Real.exp_le_exp.mpr hlog'
      _ = Real.exp (12 * entropicRuzsaDist p q) * Real.exp (Real.log (4 : ℝ)) := by
          rw [Real.exp_add, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
      _ = 4 * Real.exp (12 * entropicRuzsaDist p q) := by
          rw [Real.exp_log (by norm_num)]; ring
  refine ⟨S, hS, hdent', hdstar', ?_⟩
  rwa [div_le_iff₀ hS_pos] at hexp

/-- Elementary bound `h(u) ≤ u * log(1 / u) + u` for `0 < u ≤ 1 / 2`. -/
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

/-- Elementary exponential upper bound `exp x - 1 ≤ (50 / 9) * x` for `0 ≤ x ≤ 11 / 5`. -/
private lemma exp_sub_one_le_mul {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 11 / 5) :
    Real.exp x - 1 ≤ (50 / 9) * x := by
  have hexp_M : Real.exp (11 / 5 : ℝ) ≤ 119 / 9 := by
    have h8 : Real.exp (11 / 40 : ℝ) ≤ 40 / 29 := by
      have h := Real.add_one_le_exp (-(11 / 40 : ℝ))
      have hpos : (0 : ℝ) < -(11 / 40 : ℝ) + 1 := by norm_num
      have hexp_inv : Real.exp (11 / 40 : ℝ) = (Real.exp (-(11 / 40 : ℝ)))⁻¹ := by
        rw [Real.exp_neg, inv_inv]
      rw [hexp_inv]
      calc (Real.exp (-(11 / 40 : ℝ)))⁻¹ ≤ (-(11 / 40 : ℝ) + 1)⁻¹ := inv_anti₀ hpos h
        _ = 40 / 29 := by norm_num
    have hpow : Real.exp (11 / 5 : ℝ) = Real.exp (11 / 40 : ℝ) ^ 8 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    calc Real.exp (11 / 40 : ℝ) ^ 8 ≤ (40 / 29 : ℝ) ^ 8 :=
          pow_le_pow_left₀ (Real.exp_nonneg _) h8 8
      _ ≤ 119 / 9 := by norm_num
  let M : ℝ := 11 / 5
  have hM_pos : 0 < M := by norm_num [M]
  have ht0 : 0 ≤ x / M := div_nonneg hx₀ hM_pos.le
  have ht1 : x / M ≤ 1 := (div_le_one hM_pos).mpr hx₁
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ M)
    (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    div_mul_cancel₀ _ hM_pos.ne'] at hconv
  have hslope' : (Real.exp M - 1) / M ≤ 50 / 9 := by
    dsimp [M]; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 11 / 5)]; linarith
  calc Real.exp x - 1 ≤ (x / M) * (Real.exp M - 1) := by linarith
    _ = ((Real.exp M - 1) / M) * x := by ring
    _ ≤ (50 / 9) * x := mul_le_mul_of_nonneg_right hslope' hx₀

/-- **Special case (ii) ($0 < \varepsilon \le \frac{1}{16}$, $C = \varepsilon^{-1/2}$)**: if
$d_{\mathrm{ent}}(p, q) = \varepsilon$ with $0 < \varepsilon \le \frac{1}{16}$, then choosing
$C = \varepsilon^{-1/2}$ yields a nonempty finite subset $S \subseteq G$ such that
$$d_{\mathrm{ent}}(U_S, q) \le d^*_{\mathrm{ent}}(U_S, q) \le
  2\,\varepsilon^{1/2}\log\frac{1}{\varepsilon}$$
and
$$|S - S| \le \left(1 + 20\,\varepsilon^{1/2}\log\frac{1}{\varepsilon}\right)|S|.$$ -/
theorem exists_finset_entropicRuzsaDist_small [DecidableEq G]
    {p q : PMF G} (hp : p.support.Finite) (hq : q.support.Finite)
    {ε : ℝ} (hε_eq : entropicRuzsaDist p q = ε) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 16) :
    ∃ (S : Finset G) (hS : S.Nonempty),
      entropicRuzsaDist (PMF.uniformFinset S hS) q ≤ 2 * Real.sqrt ε * Real.log (1 / ε) ∧
      maxEntropicRuzsaDist (PMF.uniformFinset S hS) q ≤ 2 * Real.sqrt ε * Real.log (1 / ε) ∧
      (#(S - S) : ℝ) ≤ (1 + 20 * Real.sqrt ε * Real.log (1 / ε)) * (#S : ℝ) := by
  let s := Real.sqrt ε
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hε_pos
  have hs_sq : s ^ 2 = ε := Real.sq_sqrt hε_pos.le
  have hs_le : s ≤ 1 / 4 := by
    have h16 : Real.sqrt (1 / 16 : ℝ) = 1 / 4 := by
      rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact (Real.sqrt_le_sqrt hε_le).trans_eq h16
  let C := 1 / s
  have hC_ge4 : 4 ≤ C := by dsimp [C]; rw [le_div_iff₀ hs_pos]; linarith
  obtain ⟨S, hS, hdstar, hlog⟩ :=
    exists_finset_maxEntropicRuzsaDist_and_sub_le (C := C) hC_ge4 hp hq
  rw [hε_eq] at hdstar hlog
  have h2_div_C : 2 / C = 2 * s := by dsimp [C]; field_simp
  have hbin_symm : Real.binEntropy (1 - 2 / C) = Real.binEntropy (2 * s) := by
    rw [h2_div_C, Real.binEntropy_one_sub]
  have h2s_pos : 0 < 2 * s := by positivity
  have h2s_le : 2 * s ≤ 1 / 2 := by linarith
  have hbin_le := binEntropy_le_mul_log_inv_add h2s_pos h2s_le
  have hlog_2s : Real.log (1 / (2 * s)) = Real.log (1 / ε) / 2 - Real.log 2 := by
    have h1 : 1 / (2 * s) = (1 / s) / 2 := by ring
    have h2 : Real.log (1 / s) = Real.log (1 / ε) / 2 := by
      have hsq : (1 / s) ^ 2 = 1 / ε := by rw [div_pow, one_pow, hs_sq]
      rw [← hsq, Real.log_pow, Nat.cast_ofNat]; ring
    rw [h1, Real.log_div (div_pos one_pos hs_pos).ne' (by norm_num), h2]
  have hlog2_lb : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_ub : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hlog_inv_ge : 4 * Real.log 2 ≤ Real.log (1 / ε) := by
    have h16 : (16 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε_pos]; linarith
    have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 16) h16]
  have hC_mul_eps : (C + 2) * ε = s + 2 * s ^ 2 := by
    dsimp [C]; rw [← hs_sq]; field_simp
  have hrhs_le_9_5 : (C + 2) * ε + Real.binEntropy (1 - 2 / C) ≤
      (9 / 5 : ℝ) * s * Real.log (1 / ε) := by
    rw [hC_mul_eps, hbin_symm]
    have h1 : Real.binEntropy (2 * s) ≤ s * Real.log (1 / ε) + s * (2 - 2 * Real.log 2) := by
      have hmul : 2 * s * Real.log (1 / (2 * s)) = s * Real.log (1 / ε) - 2 * s * Real.log 2 := by
        rw [hlog_2s]; ring
      linarith [hbin_le]
    have hcoef : 3 + 2 * s - 2 * Real.log 2 ≤ (4 / 5 : ℝ) * Real.log (1 / ε) := by linarith
    have hmul_coef := mul_le_mul_of_nonneg_left hcoef hs_pos.le
    have hsq_eq : s * (2 * s) = 2 * s ^ 2 := by ring
    linarith
  have hlog_pos : 0 < Real.log (1 / ε) := by linarith
  have hdstar_bound : maxEntropicRuzsaDist (PMF.uniformFinset S hS) q ≤
      2 * s * Real.log (1 / ε) := by
    have : (9 / 5 : ℝ) * s * Real.log (1 / ε) ≤ 2 * s * Real.log (1 / ε) := by
      have hpos : 0 ≤ s * Real.log (1 / ε) := mul_nonneg hs_pos.le hlog_pos.le
      linarith
    linarith
  have hdent_bound : entropicRuzsaDist (PMF.uniformFinset S hS) q ≤
      2 * s * Real.log (1 / ε) :=
    (entropicRuzsaDist_le_maxEntropicRuzsaDist (PMF.finite_support_uniformFinset S hS) hq).trans
      hdstar_bound
  let L := (2 * C + 4) * ε + 2 * Real.binEntropy (1 - 2 / C)
  have hL_nn : 0 ≤ L := by
    have hb_nn : 0 ≤ Real.binEntropy (1 - 2 / C) := by
      rw [hbin_symm]; exact Real.binEntropy_nonneg h2s_pos.le (by linarith)
    dsimp [L]; positivity
  have hL_le_lin : L ≤ (18 / 5 : ℝ) * s * Real.log (1 / ε) := by
    dsimp [L]; linarith [hrhs_le_9_5]
  have hL_le_top : L ≤ 11 / 5 := by
    have hb_le : Real.binEntropy (1 - 2 / C) ≤ Real.log 2 := Real.binEntropy_le_log_two
    have hc_le : (2 * C + 4) * ε ≤ 3 / 4 := by
      have heq : (2 * C + 4) * ε = 2 * s + 4 * s ^ 2 := by linarith [hC_mul_eps]
      have hs2 : s ^ 2 ≤ 1 / 16 := by rw [hs_sq]; exact hε_le
      linarith
    dsimp [L]; linarith
  have hexp_L : Real.exp L - 1 ≤ 20 * s * Real.log (1 / ε) := by
    have h4 := exp_sub_one_le_mul hL_nn hL_le_top
    calc Real.exp L - 1 ≤ (50 / 9) * L := h4
      _ ≤ (50 / 9) * ((18 / 5 : ℝ) * s * Real.log (1 / ε)) :=
          mul_le_mul_of_nonneg_left hL_le_lin (by norm_num)
      _ = 20 * s * Real.log (1 / ε) := by ring
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS.card_pos
  have hSS_pos : (0 : ℝ) < #(S - S) := Nat.cast_pos.mpr (hS.sub hS).card_pos
  have hdiv_le : (#(S - S) : ℝ) / (#S : ℝ) ≤ 1 + 20 * s * Real.log (1 / ε) := by
    calc (#(S - S) : ℝ) / (#S : ℝ)
        = Real.exp (Real.log ((#(S - S) : ℝ) / (#S : ℝ))) :=
          (Real.exp_log (div_pos hSS_pos hS_pos)).symm
      _ ≤ Real.exp L := Real.exp_le_exp.mpr hlog
      _ ≤ 1 + 20 * s * Real.log (1 / ε) := by linarith
  refine ⟨S, hS, hdent_bound, hdstar_bound, ?_⟩
  rwa [div_le_iff₀ hS_pos] at hdiv_le

end RandomVariablesToSets

section Homomorphisms

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

private lemma sum_toReal_eq_one_of_supp_subset {α : Type*} {p : PMF α} {s : Finset α}
    (hs : p.support ⊆ (s : Set α)) : ∑ x ∈ s, (p x).toReal = 1 := by
  have h1 : ∑ x ∈ s, p x = 1 := by
    rw [← p.tsum_coe]
    exact (tsum_eq_sum fun x hx ↦ (p.apply_eq_zero_iff x).2 fun h ↦ hx (hs h)).symm
  rw [← ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x, h1, ENNReal.toReal_one]

/-- **Behaviour of entropic Ruzsa distance under homomorphisms**: for any additive homomorphism
$\pi : G \to+ H$ and finitely supported $G$-valued random variables $p_1, p_2$ with pushforwards
$q_1 = \pi(p_1)$ and $q_2 = \pi(p_2)$,
$$d_{\mathrm{ent}}(q_1, q_2) + \sum_{y_1, y_2} q_1(y_1)\,q_2(y_2)\,
  d_{\mathrm{ent}}\bigl((p_1 \mid \pi = y_1), (p_2 \mid \pi = y_2)\bigr)
  \le d_{\mathrm{ent}}(p_1, p_2).$$ -/
theorem entropicRuzsaDist_addMonoidHom_ge_sum (π : G →+ H) {p₁ p₂ : PMF G}
    (hp₁ : p₁.support.Finite) (hp₂ : p₂.support.Finite) :
    let q₁ := p₁.map π
    let q₂ := p₂.map π
    entropicRuzsaDist q₁ q₂ +
      ∑ y₁ ∈ (hp₁.image π).toFinset, ∑ y₂ ∈ (hp₂.image π).toFinset,
        (if hy₁ : q₁ y₁ ≠ 0 then
          if hy₂ : q₂ y₂ ≠ 0 then
            (q₁ y₁).toReal * (q₂ y₂).toReal *
              entropicRuzsaDist (p₁.fiberCond π y₁ hy₁) (p₂.fiberCond π y₂ hy₂)
          else 0
        else 0) ≤ entropicRuzsaDist p₁ p₂ := by
  classical
  intro q₁ q₂
  let S₁ := (hp₁.image π).toFinset
  let S₂ := (hp₂.image π).toFinset
  have hq₁_supp : q₁.support ⊆ (S₁ : Set H) := by simp [q₁, S₁, PMF.support_map]
  have hq₂_supp : q₂.support ⊆ (S₂ : Set H) := by simp [q₂, S₂, PMF.support_map]
  have hq₁_sum1 : ∑ y₁ ∈ S₁, (q₁ y₁).toReal = 1 := sum_toReal_eq_one_of_supp_subset hq₁_supp
  have hq₂_sum1 : ∑ y₂ ∈ S₂, (q₂ y₂).toReal = 1 := sum_toReal_eq_one_of_supp_subset hq₂_supp
  have hgroup₁ := pmfEntropy_grouping hp₁ π hq₁_supp
  have hgroup₂ := pmfEntropy_grouping hp₂ π hq₂_supp
  let prodG := p₁.prod p₂
  have hprodG_fin : prodG.support.Finite := by rw [PMF.support_prod]; exact hp₁.prod hp₂
  let f : G × G → G × (H × H) := fun x ↦ (x.1 - x.2, (π x.1, π x.2))
  let ρ := prodG.map f
  have hρ_fin : ρ.support.Finite := by rw [PMF.support_map]; exact hprodG_fin.image f
  have hρ_snd : ρ.map Prod.snd = q₁.prod q₂ := by
    dsimp only [ρ]; rw [PMF.map_comp]
    have hcomp : Prod.snd ∘ f = Prod.map π π := rfl
    rw [hcomp, PMF.prod_map]
  have hρ_snd_supp : (ρ.map Prod.snd).support ⊆ ((S₁ ×ˢ S₂ : Finset (H × H)) : Set (H × H)) := by
    rw [hρ_snd, PMF.support_prod, Finset.coe_product]
    exact Set.prod_mono hq₁_supp hq₂_supp
  have hgroup_ρ := pmfEntropy_grouping hρ_fin Prod.snd hρ_snd_supp
  have hfib_ρ : ∀ (y₁ y₂ : H) (hy₁ : q₁ y₁ ≠ 0) (hy₂ : q₂ y₂ ≠ 0),
      have hy : ρ.map Prod.snd (y₁, y₂) ≠ 0 := by
        rw [hρ_snd, PMF.prod_apply]; exact mul_ne_zero hy₁ hy₂
      pmfEntropy (ρ.fiberCond Prod.snd (y₁, y₂) hy) =
        pmfEntropy ((p₁.fiberCond π y₁ hy₁).subConv (p₂.fiberCond π y₂ hy₂)) :=
    fun y₁ y₂ hy₁ hy₂ ↦ by
      intro hy
      have hinj : Set.InjOn Prod.fst (ρ.fiberCond Prod.snd (y₁, y₂) hy).support := by
        rintro ⟨d₁, p⟩ h₁ ⟨d₂, q⟩ h₂ (hd : d₁ = d₂)
        rw [PMF.support_fiberCond] at h₁ h₂
        have hp_eq : p = (y₁, y₂) := h₁.1
        have hq_eq : q = (y₁, y₂) := h₂.1
        subst hd hp_eq hq_eq; rfl
      rw [← pmfEntropy_map_of_injOn hinj]
      congr 1
      ext d
      rw [PMF.map_apply, tsum_eq_single (d, (y₁, y₂)) fun ⟨d', p⟩ hne ↦ by
        by_cases hp_eq : p = (y₁, y₂)
        · subst hp_eq; simp [show d ≠ d' from fun h ↦ hne (by subst h; rfl)]
        · by_cases hdd : d = d'
          · subst hdd; simp [PMF.fiberCond_apply, Set.mem_preimage, hp_eq]
          · simp [hdd]]
      simp only [ite_true, PMF.fiberCond_apply, hρ_snd, PMF.prod_apply, Set.mem_preimage,
        Set.mem_singleton_iff, Set.indicator_of_mem]
      rw [PMF.subConv_apply]
      have hρ_val : ρ (d, (y₁, y₂)) =
          ∑' x₁ : G, (π ⁻¹' {y₁}).indicator p₁ x₁ *
            (π ⁻¹' {y₂}).indicator p₂ (x₁ - d) := by
        dsimp only [ρ]; rw [PMF.map_apply, _root_.tsum_prod']
        refine tsum_congr fun x₁ ↦ ?_
        rw [tsum_eq_single (x₁ - d) fun x₂ hx₂ ↦ by
          simp [f, show d ≠ x₁ - x₂ from fun h ↦ hx₂ (by rw [h, sub_sub_cancel])]]
        by_cases hx₁ : π x₁ = y₁
        · by_cases hx₂ : π (x₁ - d) = y₂
          · have h1 : (d, (y₁, y₂)) = f (x₁, x₁ - d) := by
              simp [f, hx₁, ← hx₂, map_sub]
            rw [ite_eq_left h1, Set.indicator_of_mem hx₁, Set.indicator_of_mem hx₂]; rfl
          · have hne : ¬ (d, (y₁, y₂)) = f (x₁, x₁ - d) := fun h ↦ by
              injection h with _ hy; injection hy with _ hy2
              exact hx₂ hy2.symm
            have hnot₂ : x₁ - d ∉ π ⁻¹' {y₂} := fun h ↦ hx₂ h
            rw [ite_eq_right hne, Set.indicator_of_notMem hnot₂, mul_zero]
        · have hne : ¬ (d, (y₁, y₂)) = f (x₁, x₁ - d) := fun h ↦ by
            injection h with _ hy; injection hy with hy1 _
            exact hx₁ hy1.symm
          have hnot₁ : x₁ ∉ π ⁻¹' {y₁} := fun h ↦ hx₁ h
          rw [ite_eq_right hne, Set.indicator_of_notMem hnot₁, zero_mul]
      rw [hρ_val, ENNReal.mul_inv (Or.inl hy₁) (Or.inl (q₁.apply_ne_top _)),
        ← ENNReal.tsum_mul_right]
      refine tsum_congr fun x₁ ↦ ?_
      rw [PMF.fiberCond_apply, PMF.fiberCond_apply]
      dsimp only [q₁, q₂]
      ring
  let g : G × (H × H) → G × (H × H) × H := fun t ↦ (t.1, t.2, t.2.1 - t.2.2)
  have hg_inj : Function.Injective g := fun ⟨d₁, y₁⟩ ⟨d₂, y₂⟩ h ↦ by
    injection h with hd hy; injection hy with hy'; subst hd hy'; rfl
  have hτ_fin : (ρ.map g).support.Finite := by rw [PMF.support_map]; exact hρ_fin.image g
  have hsubmod := pmfEntropy_submodularity (π := ρ.map g) hτ_fin
  have hg_ent : pmfEntropy (ρ.map g) = pmfEntropy ρ := pmfEntropy_map_of_injOn hg_inj.injOn
  have hC : (ρ.map g).map (fun x : G × (H × H) × H ↦ x.2.2) = q₁.subConv q₂ := by
    rw [PMF.map_comp]
    have hcomp : ((fun x : G × (H × H) × H ↦ x.2.2) ∘ g) =
        (fun y : H × H ↦ y.1 - y.2) ∘ Prod.snd := rfl
    rw [hcomp, ← PMF.map_comp, hρ_snd]; rfl
  have hAC_ent : pmfEntropy ((ρ.map g).map (fun x : G × (H × H) × H ↦ (x.1, x.2.2))) =
      pmfEntropy (p₁.subConv p₂) := by
    have hmap_eq : (ρ.map g).map (fun x : G × (H × H) × H ↦ (x.1, x.2.2)) =
        (p₁.subConv p₂).map (fun d ↦ (d, π d)) := by
      dsimp only [ρ]; rw [PMF.map_comp, PMF.map_comp, PMF.subConv_def, PMF.map_comp]
      congr 1; funext ⟨x₁, x₂⟩; simp [g, f, map_sub]
    rw [hmap_eq, pmfEntropy_map_of_injOn (fun d₁ _ d₂ _ h ↦ by injection h)]
  have hBC_ent : pmfEntropy ((ρ.map g).map (fun x : G × (H × H) × H ↦ (x.2.1, x.2.2))) =
      pmfEntropy q₁ + pmfEntropy q₂ := by
    have hmap_eq : (ρ.map g).map (fun x : G × (H × H) × H ↦ (x.2.1, x.2.2)) =
        (q₁.prod q₂).map (fun y ↦ (y, y.1 - y.2)) := by
      rw [PMF.map_comp]
      have hcomp : ((fun x : G × (H × H) × H ↦ (x.2.1, x.2.2)) ∘ g) =
          (fun y : H × H ↦ (y, y.1 - y.2)) ∘ Prod.snd := rfl
      rw [hcomp, ← PMF.map_comp, hρ_snd]
    have hq₁_fin : q₁.support.Finite := S₁.finite_toSet.subset hq₁_supp
    have hq₂_fin : q₂.support.Finite := S₂.finite_toSet.subset hq₂_supp
    rw [hmap_eq, pmfEntropy_map_of_injOn (fun y₁ _ y₂ _ h ↦ by injection h),
      pmfEntropy_prod hq₁_fin hq₂_fin]
  rw [hg_ent, hC, hAC_ent, hBC_ent] at hsubmod
  have hρ_snd_ent : pmfEntropy (ρ.map Prod.snd) = pmfEntropy q₁ + pmfEntropy q₂ := by
    have hq₁_fin : q₁.support.Finite := S₁.finite_toSet.subset hq₁_supp
    have hq₂_fin : q₂.support.Finite := S₂.finite_toSet.subset hq₂_supp
    rw [hρ_snd, pmfEntropy_prod hq₁_fin hq₂_fin]
  have hcond_sum :
      (∑ y ∈ S₁ ×ˢ S₂,
        if hy : ρ.map Prod.snd y ≠ 0 then
          (ρ.map Prod.snd y).toReal * pmfEntropy (ρ.fiberCond Prod.snd y hy)
        else 0) =
      ∑ y₁ ∈ S₁, ∑ y₂ ∈ S₂,
        if hy₁ : q₁ y₁ ≠ 0 then
          if hy₂ : q₂ y₂ ≠ 0 then
            (q₁ y₁).toReal * (q₂ y₂).toReal *
              pmfEntropy ((p₁.fiberCond π y₁ hy₁).subConv (p₂.fiberCond π y₂ hy₂))
          else 0
        else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ ?_
    by_cases hy₁ : q₁ y₁ ≠ 0
    · by_cases hy₂ : q₂ y₂ ≠ 0
      · have hy : ρ.map Prod.snd (y₁, y₂) ≠ 0 := by
          rw [hρ_snd, PMF.prod_apply]; exact mul_ne_zero hy₁ hy₂
        rw [dite_eq_left hy, dite_eq_left hy₁, dite_eq_left hy₂, hfib_ρ y₁ y₂ hy₁ hy₂,
          hρ_snd, PMF.prod_apply, ENNReal.toReal_mul]
      · have hy : ¬ (ρ.map Prod.snd (y₁, y₂) ≠ 0) := by
          push Not at hy₂ ⊢; rw [hρ_snd, PMF.prod_apply, hy₂, mul_zero]
        rw [dite_eq_right hy, dite_eq_left hy₁, dite_eq_right hy₂]
    · have hy : ¬ (ρ.map Prod.snd (y₁, y₂) ≠ 0) := by
        push Not at hy₁ ⊢; rw [hρ_snd, PMF.prod_apply, hy₁, zero_mul]
      rw [dite_eq_right hy, dite_eq_right hy₁]
  have hcond₁_double :
      (∑ y₁ ∈ S₁, if hy₁ : q₁ y₁ ≠ 0 then (q₁ y₁).toReal * pmfEntropy (p₁.fiberCond π y₁ hy₁)
        else 0) =
      ∑ y₁ ∈ S₁, ∑ y₂ ∈ S₂,
        if hy₁ : q₁ y₁ ≠ 0 then
          if hy₂ : q₂ y₂ ≠ 0 then
            (q₁ y₁).toReal * (q₂ y₂).toReal * pmfEntropy (p₁.fiberCond π y₁ hy₁)
          else 0
        else 0 := by
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    by_cases hy₁ : q₁ y₁ ≠ 0
    · simp only [dite_eq_left hy₁]
      have hsum₂ : (∑ y₂ ∈ S₂, if _ : q₂ y₂ ≠ 0 then
          (q₁ y₁).toReal * (q₂ y₂).toReal * pmfEntropy (p₁.fiberCond π y₁ hy₁) else 0) =
          ∑ y₂ ∈ S₂, (q₂ y₂).toReal * ((q₁ y₁).toReal * pmfEntropy (p₁.fiberCond π y₁ hy₁)) :=
        Finset.sum_congr rfl fun y₂ _ ↦ by
          by_cases hy₂ : q₂ y₂ ≠ 0
          · rw [dite_eq_left hy₂]; ring
          · push Not at hy₂; simp [hy₂]
      rw [hsum₂, ← Finset.sum_mul, hq₂_sum1, one_mul]
    · simp [hy₁]
  have hcond₂_double :
      (∑ y₂ ∈ S₂, if hy₂ : q₂ y₂ ≠ 0 then (q₂ y₂).toReal * pmfEntropy (p₂.fiberCond π y₂ hy₂)
        else 0) =
      ∑ y₁ ∈ S₁, ∑ y₂ ∈ S₂,
        if hy₁ : q₁ y₁ ≠ 0 then
          if hy₂ : q₂ y₂ ≠ 0 then
            (q₁ y₁).toReal * (q₂ y₂).toReal * pmfEntropy (p₂.fiberCond π y₂ hy₂)
          else 0
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
    by_cases hy₂ : q₂ y₂ ≠ 0
    · simp only [dite_eq_left hy₂]
      have hsum₁ : (∑ y₁ ∈ S₁, if _ : q₁ y₁ ≠ 0 then
          (q₁ y₁).toReal * (q₂ y₂).toReal * pmfEntropy (p₂.fiberCond π y₂ hy₂) else 0) =
          ∑ y₁ ∈ S₁, (q₁ y₁).toReal * ((q₂ y₂).toReal * pmfEntropy (p₂.fiberCond π y₂ hy₂)) :=
        Finset.sum_congr rfl fun y₁ _ ↦ by
          by_cases hy₁ : q₁ y₁ ≠ 0
          · rw [dite_eq_left hy₁]; ring
          · push Not at hy₁; simp [hy₁]
      rw [hsum₁, ← Finset.sum_mul, hq₁_sum1, one_mul]
    · simp [hy₂]
  have hdouble_dist :
      (∑ y₁ ∈ S₁, ∑ y₂ ∈ S₂,
        if hy₁ : q₁ y₁ ≠ 0 then
          if hy₂ : q₂ y₂ ≠ 0 then
            (q₁ y₁).toReal * (q₂ y₂).toReal *
              entropicRuzsaDist (p₁.fiberCond π y₁ hy₁) (p₂.fiberCond π y₂ hy₂)
          else 0
        else 0) =
      (pmfEntropy ρ - (pmfEntropy q₁ + pmfEntropy q₂)) -
        ((pmfEntropy p₁ - pmfEntropy q₁) + (pmfEntropy p₂ - pmfEntropy q₂)) / 2 := by
    have hlin :
        (∑ y₁ ∈ S₁, ∑ y₂ ∈ S₂,
          if hy₁ : q₁ y₁ ≠ 0 then
            if hy₂ : q₂ y₂ ≠ 0 then
              (q₁ y₁).toReal * (q₂ y₂).toReal *
                entropicRuzsaDist (p₁.fiberCond π y₁ hy₁) (p₂.fiberCond π y₂ hy₂)
            else 0
          else 0) =
        (∑ y₁ ∈ S₁, ∑ y₂ ∈ S₂,
          if hy₁ : q₁ y₁ ≠ 0 then
            if hy₂ : q₂ y₂ ≠ 0 then
              (q₁ y₁).toReal * (q₂ y₂).toReal *
                pmfEntropy ((p₁.fiberCond π y₁ hy₁).subConv (p₂.fiberCond π y₂ hy₂))
            else 0
          else 0) -
        ((∑ y₁ ∈ S₁, ∑ y₂ ∈ S₂,
          if hy₁ : q₁ y₁ ≠ 0 then
            if hy₂ : q₂ y₂ ≠ 0 then
              (q₁ y₁).toReal * (q₂ y₂).toReal * pmfEntropy (p₁.fiberCond π y₁ hy₁)
            else 0
          else 0) +
        (∑ y₁ ∈ S₁, ∑ y₂ ∈ S₂,
          if hy₁ : q₁ y₁ ≠ 0 then
            if hy₂ : q₂ y₂ ≠ 0 then
              (q₁ y₁).toReal * (q₂ y₂).toReal * pmfEntropy (p₂.fiberCond π y₂ hy₂)
            else 0
          else 0)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      by_cases hy₁ : q₁ y₁ ≠ 0 <;> by_cases hy₂ : q₂ y₂ ≠ 0
      · simp only [dite_eq_left hy₁, dite_eq_left hy₂, entropicRuzsaDist_def]; ring
      · simp [hy₁, hy₂]
      · simp [hy₁]
      · simp [hy₁]
    rw [hlin, ← hcond_sum, ← hcond₁_double, ← hcond₂_double]
    dsimp only [q₁, q₂] at hgroup₁ hgroup₂ ⊢
    rw [hρ_snd_ent] at hgroup_ρ
    linarith
  rw [hdouble_dist, entropicRuzsaDist_def q₁ q₂, entropicRuzsaDist_def p₁ p₂]
  linarith

/-- **Contraction of entropic Ruzsa distance under homomorphisms**: for any additive homomorphism
$\pi : G \to+ H$ and finitely supported $p_1, p_2 : \mathrm{PMF}\,G$,
$d_{\mathrm{ent}}(\pi(p_1), \pi(p_2)) \le d_{\mathrm{ent}}(p_1, p_2)$. -/
theorem entropicRuzsaDist_map_addMonoidHom_le (π : G →+ H) {p₁ p₂ : PMF G}
    (hp₁ : p₁.support.Finite) (hp₂ : p₂.support.Finite) :
    entropicRuzsaDist (p₁.map π) (p₂.map π) ≤ entropicRuzsaDist p₁ p₂ := by
  have hmain := entropicRuzsaDist_addMonoidHom_ge_sum π hp₁ hp₂
  have hnn : 0 ≤ ∑ y₁ ∈ (hp₁.image π).toFinset, ∑ y₂ ∈ (hp₂.image π).toFinset,
      (if hy₁ : p₁.map π y₁ ≠ 0 then
        if hy₂ : p₂.map π y₂ ≠ 0 then
          (p₁.map π y₁).toReal * (p₂.map π y₂).toReal *
            entropicRuzsaDist (p₁.fiberCond π y₁ hy₁) (p₂.fiberCond π y₂ hy₂)
        else 0
      else 0) :=
    Finset.sum_nonneg fun y₁ _ ↦ Finset.sum_nonneg fun y₂ _ ↦ by
      split_ifs with hy₁ hy₂
      · have hf₁ : (p₁.fiberCond π y₁ hy₁).support.Finite :=
          hp₁.subset fun x hx ↦ (by rw [PMF.support_fiberCond] at hx; exact hx.2)
        have hf₂ : (p₂.fiberCond π y₂ hy₂).support.Finite :=
          hp₂.subset fun x hx ↦ (by rw [PMF.support_fiberCond] at hx; exact hx.2)
        exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          (entropicRuzsaDist_nonneg hf₁ hf₂)
      · exact le_rfl
      · exact le_rfl
  linarith

/-- **Contraction of entropic doubling under homomorphisms**: for any additive homomorphism
$\pi : G \to+ H$ and finitely supported $p : \mathrm{PMF}\,G$,
$\sigma_{\mathrm{ent}}[\pi(p)] \le \sigma_{\mathrm{ent}}[p]$. -/
theorem entropicDoubling_map_addMonoidHom_le (π : G →+ H) {p : PMF G}
    (hp : p.support.Finite) :
    entropicDoubling (p.map π) ≤ entropicDoubling p := by
  rw [entropicDoubling_eq_exp_entropicRuzsaDist_neg,
    entropicDoubling_eq_exp_entropicRuzsaDist_neg]
  have hneg : (p.map π).map Neg.neg = (p.map Neg.neg).map π := by
    rw [PMF.map_comp, PMF.map_comp]; congr 1; funext x; exact (map_neg π x).symm
  rw [hneg]
  have hp_neg : (p.map Neg.neg).support.Finite := by rw [PMF.support_map]; exact hp.image _
  exact Real.exp_le_exp.mpr (entropicRuzsaDist_map_addMonoidHom_le π hp hp_neg)

end Homomorphisms

end Papers.arxiv_2306_13403

end
