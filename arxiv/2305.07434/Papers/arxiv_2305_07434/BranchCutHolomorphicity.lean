module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred Kume, Tomonari Sei, Andrew T. A.
   Wood, "A branch cut approach to the probability density and distribution functions of a
   linear combination of central and non-central Chi-square random variables", arXiv:2305.07434
   (v1), https://arxiv.org/abs/2305.07434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07434.Defs
public import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
public import TauCeti.Analysis.Contour.Curve.Rectangle
public import TauCeti.Analysis.Contour.Cycle.Circle

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Holomorphicity, Schwarz Reflection, Bounds, and Contour Cycles for Branch Cuts

Analytic continuation, Schwarz reflection, asymptotic bounds, and TauCeti `Cycle` contours for
`pairInvSqrt` and `branchCutIntegrand` (`arXiv:2305.07434v1`, `Univariate_integral_reduced.tex`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped ComplexConjugate Interval Topology

namespace Papers.arxiv_2305_07434

/-! ### 1. Singular Locus Closedness and Odd/Even Cut Combinatorics -/

private lemma isClosed_ofReal_Icc (a b : ℝ) : IsClosed (((↑) : ℝ → ℂ) '' Icc a b) :=
  (isCompact_Icc.image Complex.continuous_ofReal).isClosed

/-- Closedness of `branchCutSegments θ n` in `ℂ`. -/
theorem isClosed_branchCutSegments {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) :
    IsClosed (branchCutSegments θ n) := by
  rw [branchCutSegments_def]
  refine IsClosed.union ((finiteBranchCutPairs θ n).finite_toSet.isClosed_biUnion fun ab _ ↦
    isClosed_ofReal_Icc (-ab.2) (-ab.1)) ?_
  cases unboundedBranchCutStart θ n with
  | none => exact isClosed_empty
  | some c =>
    rw [Option.elim_some, show ((↑) : ℝ → ℂ) '' Iic (-c) = {z : ℂ | z.im = 0 ∧ z.re ≤ -c} from
      Set.ext fun z ↦ ⟨fun ⟨_, h, e⟩ ↦ e ▸ ⟨rfl, h⟩,
        fun ⟨i, r⟩ ↦ ⟨z.re, r, Complex.ext rfl i.symm⟩⟩]
    exact (isClosed_singleton.preimage Complex.continuous_im).inter
      (isClosed_Iic.preimage Complex.continuous_re)

/-- Closedness of the singular set `integrandSingularSet θ n` in `ℂ`. -/
theorem isClosed_integrandSingularSet {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) :
    IsClosed (integrandSingularSet θ n) := by
  rw [integrandSingularSet_def, show {t : ℂ | ∃ i : Fin p, t = -(θ i : ℂ)} =
      ⋃ i : Fin p, {-(θ i : ℂ)} from by ext t; simp [eq_comm] ]
  exact (isClosed_branchCutSegments θ n).union
    (isClosed_iUnion_of_finite fun _ ↦ isClosed_singleton)

/-- Every point of `integrandSingularSet θ n` is real, so `t.im ≠ 0` lies outside. -/
theorem notMem_integrandSingularSet_of_im_ne_zero {p : ℕ} {θ : Fin p → ℝ} {n : Fin p → ℕ}
    {t : ℂ} (ht : t.im ≠ 0) : t ∉ integrandSingularSet θ n := by
  rw [integrandSingularSet_def, branchCutSegments_def]; rintro ((hfin | hunb) | ⟨i, rfl⟩)
  · rcases mem_iUnion₂.mp hfin with ⟨_, _, _, _, rfl⟩; exact ht rfl
  · cases hc : unboundedBranchCutStart θ n with
    | none => simp [hc] at hunb
    | some _ => rw [hc, Option.elim_some] at hunb; rcases hunb with ⟨_, _, rfl⟩; exact ht rfl
  · exact ht (by simp)

private lemma pairwise_oddIndices {p : ℕ} (n : Fin p → ℕ) : (oddIndices n).Pairwise (· < ·) :=
  oddIndices_def n ▸ (List.pairwise_iff_getElem.mpr fun _ _ _ _ h ↦ by simpa using h).filter _
private lemma pairAdjacent_prod_mul_oddTail {α : Type*} (L : List α) (f : α → ℂ) :
    ((pairAdjacent L).map fun q ↦ f q.1 * f q.2).prod * (oddTail L).elim 1 f =
      (L.map f).prod := match L with
  | [] | [_] => by simp
  | _ :: _ :: r => by
    simp only [pairAdjacent_cons_cons, oddTail_cons_cons, List.map_cons, List.prod_cons,
      mul_assoc]
    rw [pairAdjacent_prod_mul_oddTail r f]
private lemma mem_of_oddTail_eq_some {α : Type*} {k : α} :
    ∀ {L : List α}, oddTail L = some k → k ∈ L
  | [] => by simp
  | [_] => fun hk ↦ by simp only [oddTail_singleton, Option.some.injEq] at hk; simp [hk]
  | _ :: _ :: _ => fun hk ↦ List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (mem_of_oddTail_eq_some (by simpa using hk)))
private lemma oddTail_eq_none_iff {α : Type*} (L : List α) :
    oddTail L = none ↔ Even L.length := match L with
  | [] | [_] => by simp
  | _ :: _ :: r => by simp [oddTail_cons_cons, oddTail_eq_none_iff r, Nat.even_add]
private lemma pairAdjacent_mem_lt {α : Type*} [Preorder α] :
    ∀ {L : List α}, L.Pairwise (· < ·) → ∀ {q : α × α}, q ∈ pairAdjacent L →
      q.1 ∈ L ∧ q.2 ∈ L ∧ q.1 < q.2
  | [], _, _, hq | [_], _, _, hq => by simp at hq
  | _ :: b :: _, hL, _, hq => by
    rcases List.pairwise_cons.mp hL with ⟨h1, hL2⟩
    rcases List.mem_cons.mp (by simpa using hq) with rfl | hq
    · exact ⟨by simp, by simp, h1 b (by simp)⟩
    · obtain ⟨a1, a2, alt⟩ := pairAdjacent_mem_lt (List.pairwise_cons.mp hL2).2 hq
      exact ⟨by simp [a1], by simp [a2], alt⟩
private lemma pairAdjacent_nodup {α : Type*} [Preorder α] :
    ∀ {L : List α}, L.Pairwise (· < ·) → (pairAdjacent L).Nodup
  | [], _ | [_], _ => by simp
  | a :: _ :: _, hL => by
    rcases List.pairwise_cons.mp hL with ⟨h1, hL2⟩
    rw [pairAdjacent_cons_cons, List.nodup_cons]
    exact ⟨fun hm ↦ lt_irrefl a (h1 a (by simp [(pairAdjacent_mem_lt
      (List.pairwise_cons.mp hL2).2 hm).1])), pairAdjacent_nodup (List.pairwise_cons.mp hL2).2⟩
private lemma pairAdjacent_lt_oddTail {α : Type*} [Preorder α] {k : α} :
    ∀ {L : List α}, L.Pairwise (· < ·) → oddTail L = some k →
      ∀ {q : α × α}, q ∈ pairAdjacent L → q.2 < k
  | [], _, _, _, hq | [_], _, _, _, hq => by simp at hq
  | _ :: _ :: _, hL, hk, _, hq => by
    have hL' := List.pairwise_cons.mp (List.pairwise_cons.mp hL).2
    rcases List.mem_cons.mp (by simpa using hq) with rfl | hq
    · exact hL'.1 k (mem_of_oddTail_eq_some (by simpa using hk))
    · exact pairAdjacent_lt_oddTail hL'.2 (by simpa using hk) hq
private lemma mem_pairAdjacent_or_oddTail {α : Type*} {x : α} :
    ∀ {L : List α}, x ∈ L → (∃ q ∈ pairAdjacent L, x = q.1 ∨ x = q.2) ∨ oddTail L = some x
  | [], hx => by simp at hx
  | [_], hx => Or.inr ((List.mem_singleton.mp hx) ▸ oddTail_singleton x)
  | a :: b :: _, hx => by
    rcases List.mem_cons.mp hx with rfl | hxb
    · exact Or.inl ⟨(x, b), by simp, Or.inl rfl⟩
    · rcases List.mem_cons.mp hxb with rfl | hx'
      · exact Or.inl ⟨(a, x), by simp, Or.inr rfl⟩
      · exact (mem_pairAdjacent_or_oddTail hx').imp (fun ⟨q, hq, h⟩ ↦ ⟨q, by simp [hq], h⟩)
          fun hk ↦ by simpa using hk
private lemma pairAdjacent_lt_or_gt_mem {α : Type*} [Preorder α] {p q : α × α} :
    ∀ {L : List α}, L.Pairwise (· < ·) → p ∈ pairAdjacent L → q ∈ pairAdjacent L →
      p ≠ q → p.2 < q.1 ∨ q.2 < p.1
  | [], _, hp, _, _ | [_], _, hp, _, _ => by simp at hp
  | _ :: _ :: _, hL, hp, hq, hpq => by
    have hL' := List.pairwise_cons.mp (List.pairwise_cons.mp hL).2
    rcases List.mem_cons.mp (by simpa using hp) with rfl | hp <;>
      rcases List.mem_cons.mp (by simpa using hq) with rfl | hq
    · exact absurd rfl hpq
    · exact Or.inl (hL'.1 q.1 (pairAdjacent_mem_lt hL'.2 hq).1)
    · exact Or.inr (hL'.1 p.1 (pairAdjacent_mem_lt hL'.2 hp).1)
    · exact pairAdjacent_lt_or_gt_mem hL'.2 hp hq hpq
private lemma odd_countP_lt_iff {α : Type*} [LinearOrder α] {L : List α}
    (hL : L.Pairwise (· < ·)) {z : α} (hz : z ∉ L) : Odd (L.countP (· < z)) ↔
      (∃ q ∈ pairAdjacent L, q.1 < z ∧ z < q.2) ∨ (∃ k, oddTail L = some k ∧ k < z) := by
  match L with
  | [] => simp
  | [a] =>
    rcases lt_or_gt_of_ne (by simpa using hz : z ≠ a) with h | h <;> simp [h, not_lt.mpr h.le]
  | a :: b :: r =>
    have hL₀ := hL; rw [List.pairwise_cons] at hL; have hL' := List.pairwise_cons.mp hL.2
    rcases lt_or_gt_of_ne (fun h ↦ hz (by simp [h]) : z ≠ a) with hza | haz
    · have h0 : ∀ y ∈ a :: b :: r, ¬y < z := fun y hy ↦ (List.mem_cons.mp hy).elim
        (fun h ↦ not_lt.mpr (h ▸ hza.le)) fun h ↦ not_lt.mpr (hza.trans (hL.1 y h)).le
      rw [List.countP_eq_zero.mpr fun y hy ↦ by simpa using h0 y hy]
      exact iff_of_false Nat.not_odd_zero (not_or.mpr ⟨fun ⟨q, hq, h1, _⟩ ↦
        h0 q.1 (pairAdjacent_mem_lt hL₀ hq).1 h1,
        fun ⟨k, hk, h⟩ ↦ h0 k (mem_of_oddTail_eq_some hk) h⟩)
    · rcases lt_or_gt_of_ne (fun h ↦ hz (by simp [h]) : z ≠ b) with hzb | hbz
      · have h0 : ∀ y ∈ r, ¬y < z := fun y hy ↦ not_lt.mpr (hzb.trans (hL'.1 y hy)).le
        rw [List.countP_cons, List.countP_cons,
          List.countP_eq_zero.mpr fun y hy ↦ by simpa using h0 y hy]
        simp only [decide_eq_true_eq, haz, ↓reduceIte, not_lt.mpr hzb.le, add_zero, zero_add]
        exact iff_of_true odd_one (Or.inl ⟨(a, b), by simp, haz, hzb⟩)
      · have ih := odd_countP_lt_iff hL'.2
          (fun h ↦ hz (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        rw [show (a :: b :: r).countP (· < z) = r.countP (· < z) + 2 by simp [haz, hbz],
          Nat.odd_add]; simp only [even_two, iff_true, ih, pairAdjacent_cons_cons,
          oddTail_cons_cons, List.mem_cons]
        exact ⟨fun h ↦ h.elim (fun ⟨q, hq, h1, h2⟩ ↦ Or.inl ⟨q, Or.inr hq, h1, h2⟩) Or.inr,
          fun h ↦ h.elim (fun ⟨q, hq, h1, h2⟩ ↦ hq.elim (fun e ↦ by
            rw [e] at h2; exact absurd (hbz.trans h2) (lt_irrefl b))
            fun hq' ↦ Or.inl ⟨q, hq', h1, h2⟩) Or.inr⟩

/-! ### 2. Holomorphicity, `naiveIntegrand` Equivalence, and Schwarz Reflection -/

private lemma add_ne_zero_div_slit {a b : ℝ} (hab : a < b) {t : ℂ}
    (ht : t ∉ ((↑) : ℝ → ℂ) '' Icc (-b) (-a)) :
    (b : ℂ) + t ≠ 0 ∧ (a : ℂ) + t ≠ 0 ∧ ((a : ℂ) + t) / ((b : ℂ) + t) ∈ Complex.slitPlane := by
  have hne {x : ℝ} (hx : x ∈ Icc (-b) (-a)) : (-x : ℂ) + t ≠ 0 :=
    fun h ↦ ht ⟨x, hx, by simpa using (eq_neg_of_add_eq_zero_right h).symm⟩
  refine ⟨by simpa using hne ⟨le_rfl, by linarith⟩, by simpa using hne ⟨by linarith, le_rfl⟩, ?_⟩
  rcases lt_trichotomy t.im 0 with him | him | him
  · exact TauCeti.div_mem_slitPlane_of_im_neg (by simpa using him) (by simpa using him)
  · have hnot : t.re < -b ∨ -a < t.re := by
      by_contra h; simp only [not_or, not_lt] at h
      exact ht ⟨t.re, h, Complex.ext rfl him.symm⟩
    rw [show t = (t.re : ℂ) from Complex.ext rfl him, ← Complex.ofReal_add,
      ← Complex.ofReal_add, ← Complex.ofReal_div]
    exact Complex.ofReal_mem_slitPlane.mpr (hnot.elim
      (fun _ ↦ div_pos_of_neg_of_neg (by linarith) (by linarith))
      fun _ ↦ div_pos (by linarith) (by linarith))
  · exact TauCeti.div_mem_slitPlane_of_im_pos (by simpa using him) (by simpa using him)
private lemma add_mem_slitPlane_of_notMem_Iic {c : ℝ} {t : ℂ}
    (hnot : t ∉ ((↑) : ℝ → ℂ) '' Iic (-c)) : (c : ℂ) + t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; by_contra! h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add] at h
  exact hnot ⟨t.re, mem_Iic.mpr (by linarith [h.1]), Complex.ext rfl h.2.symm⟩
private lemma pairInvSqrt_sq_of_slit {a b : ℝ} {t : ℂ} (ha : (a : ℂ) + t ≠ 0)
    (hb : (b : ℂ) + t ≠ 0) (hslit : ((a : ℂ) + t) / ((b : ℂ) + t) ∈ Complex.slitPlane) :
    pairInvSqrt a b t ^ 2 = (((a : ℂ) + t) * ((b : ℂ) + t))⁻¹ := by
  rw [pairInvSqrt_def, mul_pow, ← Complex.exp_nat_mul, show (2 : ℕ) * (-(1 / 2 : ℂ) *
    Complex.log (((a : ℂ) + t) / ((b : ℂ) + t))) = -Complex.log (((a : ℂ) + t) / ((b : ℂ) + t))
    by push_cast; ring, Complex.exp_neg, Complex.exp_log (Complex.slitPlane_ne_zero hslit)]
  field_simp [ha, hb]

/-- Holomorphicity of `pairInvSqrt a b` on `(((↑) : ℝ → ℂ) '' Icc (-b) (-a))ᶜ` for `a < b`. -/
theorem pairInvSqrt_differentiableOn {a b : ℝ} (hab : a < b) :
    DifferentiableOn ℂ (pairInvSqrt a b) ((((↑) : ℝ → ℂ) '' Icc (-b) (-a))ᶜ) := fun t ht ↦ by
  obtain ⟨hb, _, hq⟩ := add_ne_zero_div_slit hab (mem_compl_iff _ _ |>.mp ht)
  have hb' := (differentiableAt_id (𝕜 := ℂ) (x := t)).const_add (b : ℂ)
  exact ((hb'.inv hb |>.mul (((Complex.differentiableAt_log hq).comp t
    (((differentiableAt_id (𝕜 := ℂ) (x := t)).const_add (a : ℂ)).div hb' hb)).const_mul
    (-(1 / 2 : ℂ))).cexp).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (pairInvSqrt_def a b))).differentiableWithinAt

/-- Squaring identity for `pairInvSqrt a b` off its branch cut `[-b, -a]`. -/
theorem pairInvSqrt_sq {a b : ℝ} (hab : a < b) {t : ℂ}
    (ht : t ∉ ((↑) : ℝ → ℂ) '' Icc (-b) (-a)) :
    pairInvSqrt a b t ^ 2 = (((a : ℂ) + t) * ((b : ℂ) + t))⁻¹ :=
  let ⟨hb, ha, hq⟩ := add_ne_zero_div_slit hab ht; pairInvSqrt_sq_of_slit ha hb hq

/-- Exact modulus of `pairInvSqrt a b t` off `[-b, -a]`. -/
theorem norm_pairInvSqrt_of_notMem {a b : ℝ} (hab : a < b) {t : ℂ}
    (ht : t ∉ ((↑) : ℝ → ℂ) '' Icc (-b) (-a)) :
    ‖pairInvSqrt a b t‖ = ‖(a : ℂ) + t‖ ^ (-(1 / 2 : ℝ)) * ‖(b : ℂ) + t‖ ^ (-(1 / 2 : ℝ)) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [← norm_pow, pairInvSqrt_sq hab ht, norm_inv, norm_mul, mul_pow, ← Real.rpow_two,
    ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
  norm_num [Real.rpow_neg_one, mul_inv]; ring

private lemma pairInvSqrt_eq_naive_of_log_sub {a b : ℝ} {t : ℂ} (ha : (a : ℂ) + t ≠ 0)
    (hb : (b : ℂ) + t ≠ 0) (hb_arg : ((b : ℂ) + t).arg ≠ π)
    (harg : ((a : ℂ) + t).arg - ((b : ℂ) + t).arg ∈ Ioc (-π) π) :
    pairInvSqrt a b t = ((a : ℂ) + t) ^ (-(1 / 2 : ℂ)) * ((b : ℂ) + t) ^ (-(1 / 2 : ℂ)) := by
  have hinv : (((b : ℂ) + t)⁻¹).arg = -((b : ℂ) + t).arg := by
    rw [Complex.arg_inv, ite_eq_right_iff.mpr fun h ↦ (hb_arg h).elim]
  rw [pairInvSqrt_def, div_eq_mul_inv ((a : ℂ) + t), Complex.log_mul ha (inv_ne_zero hb)
    (by rwa [hinv, ← sub_eq_add_neg]), Complex.log_inv _ hb_arg, ← sub_eq_add_neg,
    show ((b : ℂ) + t)⁻¹ = Complex.exp (-Complex.log ((b : ℂ) + t)) by
      rw [Complex.exp_neg, Complex.exp_log hb], ← Complex.exp_add,
    Complex.cpow_def_of_ne_zero ha, Complex.cpow_def_of_ne_zero hb, ← Complex.exp_add]
  congr 1; ring

/-- On `-a < t.re` (with `a < b`), `pairInvSqrt a b t` equals the principal power product. -/
theorem pairInvSqrt_eq_naive {a b : ℝ} (hab : a < b) {t : ℂ} (ht : -a < t.re) :
    pairInvSqrt a b t = ((a : ℂ) + t) ^ (-(1 / 2 : ℂ)) * ((b : ℂ) + t) ^ (-(1 / 2 : ℂ)) := by
  have ha : 0 < ((a : ℂ) + t).re := by simp; linarith
  have hb : 0 < ((b : ℂ) + t).re := by simp; linarith
  have h1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha))
  have h2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb))
  exact pairInvSqrt_eq_naive_of_log_sub (fun h ↦ by simp [h] at ha)
    (fun h ↦ by simp [h] at hb) (Complex.arg_lt_pi_iff.mpr (Or.inl hb.le)).ne
    ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- Away from the real axis (`t.im ≠ 0`), `pairInvSqrt` equals the principal power product. -/
theorem pairInvSqrt_eq_naive_of_im_ne_zero (a b : ℝ) {t : ℂ} (ht : t.im ≠ 0) :
    pairInvSqrt a b t = ((a : ℂ) + t) ^ (-(1 / 2 : ℂ)) * ((b : ℂ) + t) ^ (-(1 / 2 : ℂ)) := by
  have him (x : ℝ) : ((x : ℂ) + t).im = t.im := by simp
  refine pairInvSqrt_eq_naive_of_log_sub (fun h ↦ ht (by simpa [h] using (him a).symm))
    (fun h ↦ ht (by simpa [h] using (him b).symm))
    (Complex.arg_lt_pi_iff.mpr (Or.inr (him b ▸ ht))).ne ?_
  rcases lt_or_gt_of_ne ht with h | h
  · exact ⟨by linarith [Complex.neg_pi_lt_arg ((a : ℂ) + t), Complex.arg_neg_iff.mpr (him b ▸ h)],
      by linarith [Complex.arg_neg_iff.mpr (him a ▸ h), Complex.neg_pi_lt_arg ((b : ℂ) + t)]⟩
  · exact ⟨by linarith [Complex.arg_nonneg_iff.mpr (him a ▸ h.le),
      Complex.arg_lt_pi_iff.mpr (Or.inr (him b ▸ ht))],
      by linarith [Complex.arg_lt_pi_iff.mpr (Or.inr (him a ▸ ht)),
        Complex.arg_nonneg_iff.mpr (him b ▸ h.le)]⟩

/-- Schwarz reflection for `pairInvSqrt a b` off `[-b, -a]`. -/
theorem pairInvSqrt_conj {a b : ℝ} (hab : a < b) {t : ℂ}
    (ht : t ∉ ((↑) : ℝ → ℂ) '' Icc (-b) (-a)) :
    pairInvSqrt a b (starRingEnd ℂ t) = starRingEnd ℂ (pairInvSqrt a b t) := by
  obtain ⟨_, _, hq⟩ := add_ne_zero_div_slit hab ht
  rw [pairInvSqrt_def, pairInvSqrt_def, map_mul, map_inv₀, ← Complex.exp_conj, map_mul,
    ← Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hq)]
  simp [Complex.conj_ofReal, map_div₀, map_neg, map_inv₀, map_ofNat]

private lemma differentiableAt_cexp_quad {ι : Type*} [Fintype ι] (θ γ : ι → ℝ) {w : ℂ}
    (hw : ∀ i : ι, (θ i : ℂ) + w ≠ 0) : DifferentiableAt ℂ
      (fun x : ℂ ↦ Complex.exp (∑ i : ι, ((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + x)))) w :=
  DifferentiableAt.cexp (DifferentiableAt.fun_sum fun i _ ↦ (differentiableAt_const _).div
    (((differentiableAt_id (𝕜 := ℂ)).const_add (θ i : ℂ)).const_mul 4)
    (mul_ne_zero (by norm_num) (hw i)))
private lemma notMem_pairCut_of_notMem {p : ℕ} {θ : Fin p → ℝ} {n : Fin p → ℕ} {t : ℂ}
    (ht : t ∉ integrandSingularSet θ n) {q : Fin p × Fin p}
    (hq : q ∈ pairAdjacent (oddIndices n)) : t ∉ ((↑) : ℝ → ℂ) '' Icc (-θ q.2) (-θ q.1) :=
  fun hcut ↦ ht (by
    rw [integrandSingularSet_def, branchCutSegments_def]
    exact Or.inl (Or.inl (mem_iUnion₂.mpr ⟨(θ q.1, θ q.2),
      by rw [finiteBranchCutPairs_def]; exact List.mem_map.mpr ⟨q, hq, rfl⟩, hcut⟩)))

/-- Holomorphicity of `branchCutIntegrand θ n γ` on `(integrandSingularSet θ n)ᶜ`. -/
theorem branchCutIntegrand_differentiableOn {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (n : Fin p → ℕ) (γ : Fin p → ℝ) :
    DifferentiableOn ℂ (branchCutIntegrand θ n γ) ((integrandSingularSet θ n)ᶜ) := fun t ht ↦ by
  have ht_s : t ∉ integrandSingularSet θ n := mem_compl_iff _ _ |>.mp ht
  have hpole : ∀ i : Fin p, (θ i : ℂ) + t ≠ 0 := fun i h ↦
    ht_s (by rw [integrandSingularSet_def]; exact Or.inr ⟨i, eq_neg_of_add_eq_zero_right h⟩)
  have hpow : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∏ i : Fin p, (((θ i : ℂ) + w) ^ (n i / 2 : ℕ))⁻¹) t :=
    DifferentiableAt.fun_finsetProd (𝕜 := ℂ) fun i _ ↦ (((differentiableAt_id (𝕜 := ℂ)).const_add
      (θ i : ℂ)).pow (n i / 2)).inv (pow_ne_zero _ (hpole i))
  have hpair : DifferentiableAt ℂ (fun w : ℂ ↦
      ((finiteBranchCutPairs θ n).map fun ab ↦ pairInvSqrt ab.1 ab.2 w).prod) t := by
    simp_rw [finiteBranchCutPairs_def, List.map_map]
    suffices ∀ L : List (Fin p × Fin p), (∀ q ∈ L, q ∈ pairAdjacent (oddIndices n)) →
        DifferentiableAt ℂ (fun w ↦ (L.map fun q ↦ pairInvSqrt (θ q.1) (θ q.2) w).prod) t from
      this _ fun _ h ↦ h
    intro L; induction L with
    | nil => simp [differentiableAt_const]
    | cons q _ ih =>
      intro hsub; have hq := hsub q (by simp); have hm := notMem_pairCut_of_notMem ht_s hq
      simp only [List.map_cons, List.prod_cons]
      exact ((pairInvSqrt_differentiableOn (hθ (pairAdjacent_mem_lt (pairwise_oddIndices n)
        hq).2.2) t hm).differentiableAt ((isClosed_ofReal_Icc _ _).isOpen_compl.mem_nhds
        hm)).mul (ih fun _ h ↦ hsub _ (by simp [h]))
  have hunb : DifferentiableAt ℂ (fun w : ℂ ↦ (unboundedBranchCutStart θ n).elim 1 fun c ↦
      Complex.exp (-(1 / 2 : ℂ) * Complex.log ((c : ℂ) + w))) t := by
    cases hc : unboundedBranchCutStart θ n with
    | none => simp [differentiableAt_const]
    | some c =>
      have hslit := add_mem_slitPlane_of_notMem_Iic (c := c) fun hcut ↦ ht_s (by
        rw [integrandSingularSet_def, branchCutSegments_def, hc]; exact Or.inl (Or.inr hcut))
      exact (((Complex.differentiableAt_log hslit).comp t
        ((differentiableAt_id (𝕜 := ℂ)).const_add (c : ℂ))).const_mul (-(1 / 2 : ℂ))).cexp
  exact (((((differentiableAt_cexp_quad θ γ hpole).mul hpow).mul hpair).mul
    hunb).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (branchCutIntegrand_def θ n γ))).differentiableWithinAt

private lemma branchCutIntegrand_eq_naiveIntegrand_of {p : ℕ} (θ : Fin p → ℝ)
    (n : Fin p → ℕ) (γ : Fin p → ℝ) {t : ℂ} (ht_ne : ∀ i : Fin p, (θ i : ℂ) + t ≠ 0)
    (ht_pair : ∀ q ∈ pairAdjacent (oddIndices n), pairInvSqrt (θ q.1) (θ q.2) t =
      ((θ q.1 : ℂ) + t) ^ (-(1 / 2 : ℂ)) * ((θ q.2 : ℂ) + t) ^ (-(1 / 2 : ℂ))) :
    branchCutIntegrand θ n γ t = naiveIntegrand θ n γ t := by
  rw [branchCutIntegrand_def, naiveIntegrand_def]
  conv_rhs => rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  have hterm : ∀ i : Fin p, (((θ i : ℂ) + t) ^ ((n i : ℂ) / 2))⁻¹ =
      (((θ i : ℂ) + t) ^ (n i / 2 : ℕ))⁻¹ *
        (if Odd (n i) then ((θ i : ℂ) + t) ^ (-(1 / 2 : ℂ)) else 1) := fun i ↦ by
    rcases Nat.even_or_odd' (n i) with ⟨k, hk | hk⟩
    · simp [Nat.not_odd_iff_even.mpr ⟨k, hk ▸ two_mul k⟩, show n i / 2 = k by omega,
        show (n i : ℂ) / 2 = (k : ℂ) by rw [hk]; push_cast; ring, Complex.cpow_natCast]
    · simp [show Odd (n i) from ⟨k, hk⟩, show n i / 2 = k by omega,
        show (n i : ℂ) / 2 = (k : ℂ) + 1 / 2 by rw [hk]; push_cast; ring,
        Complex.cpow_add _ _ (ht_ne i), Complex.cpow_natCast, Complex.cpow_neg, mul_comm]
  have hodd_prod : ∏ i : Fin p, (if Odd (n i) then ((θ i : ℂ) + t) ^ (-(1 / 2 : ℂ)) else 1) =
      ((finiteBranchCutPairs θ n).map fun ab ↦ pairInvSqrt ab.1 ab.2 t).prod *
        (unboundedBranchCutStart θ n).elim 1 fun c ↦
          Complex.exp (-(1 / 2 : ℂ) * Complex.log ((c : ℂ) + t)) := by
    rw [← Finset.prod_filter, show Finset.univ.filter (fun i : Fin p ↦ Odd (n i)) =
      (oddIndices n).toFinset from by ext; simp [mem_oddIndices_iff],
      List.prod_toFinset _ (pairwise_oddIndices n).nodup, ← pairAdjacent_prod_mul_oddTail]
    congr 1
    · rw [finiteBranchCutPairs_def, List.map_map]
      exact congrArg List.prod (List.map_congr_left fun q hq ↦ (ht_pair q hq).symm)
    · rw [unboundedBranchCutStart_def]; cases hk : oddTail (oddIndices n) with
      | none => rfl
      | some k =>
        simp only [Option.map_some, Option.elim_some]
        rw [Complex.cpow_def_of_ne_zero (ht_ne k), mul_comm]
  rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib, hodd_prod]; ring

/-- On `∀ i, -(θ i) < t.re`, `branchCutIntegrand θ n γ t` recovers `naiveIntegrand θ n γ t`. -/
theorem branchCutIntegrand_eq_naiveIntegrand {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (n : Fin p → ℕ) (γ : Fin p → ℝ) {t : ℂ} (ht : ∀ i : Fin p, -(θ i) < t.re) :
    branchCutIntegrand θ n γ t = naiveIntegrand θ n γ t :=
  branchCutIntegrand_eq_naiveIntegrand_of θ n γ
    (fun i h ↦ by have hre := congrArg Complex.re h; simp at hre; linarith [ht i])
    fun q hq ↦ pairInvSqrt_eq_naive (hθ (pairAdjacent_mem_lt (pairwise_oddIndices n) hq).2.2)
      (ht q.1)

/-- Away from the real axis (`t.im ≠ 0`), `branchCutIntegrand` equals `naiveIntegrand`. -/
theorem branchCutIntegrand_eq_naiveIntegrand_of_im_ne_zero {p : ℕ} (θ : Fin p → ℝ)
    (n : Fin p → ℕ) (γ : Fin p → ℝ) {t : ℂ} (ht : t.im ≠ 0) :
    branchCutIntegrand θ n γ t = naiveIntegrand θ n γ t :=
  branchCutIntegrand_eq_naiveIntegrand_of θ n γ
    (fun _ h ↦ ht (by simpa using congrArg Complex.im h))
    fun _ _ ↦ pairInvSqrt_eq_naive_of_im_ne_zero _ _ ht

/-- Schwarz reflection for `branchCutIntegrand θ n γ` off `integrandSingularSet θ n`. -/
theorem branchCutIntegrand_conj {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (n : Fin p → ℕ) (γ : Fin p → ℝ) {t : ℂ} (ht : t ∉ integrandSingularSet θ n) :
    branchCutIntegrand θ n γ (starRingEnd ℂ t) = starRingEnd ℂ (branchCutIntegrand θ n γ t) := by
  have hpair : ((finiteBranchCutPairs θ n).map fun ab ↦
      pairInvSqrt ab.1 ab.2 (starRingEnd ℂ t)).prod =
      starRingEnd ℂ ((finiteBranchCutPairs θ n).map fun ab ↦ pairInvSqrt ab.1 ab.2 t).prod := by
    rw [map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun ab h ↦ ?_)
    rw [finiteBranchCutPairs_def, List.mem_map] at h; rcases h with ⟨q, hq, rfl⟩
    exact pairInvSqrt_conj (hθ (pairAdjacent_mem_lt (pairwise_oddIndices n) hq).2.2)
      (notMem_pairCut_of_notMem ht hq)
  have hunb : ((unboundedBranchCutStart θ n).elim 1 fun c ↦
      Complex.exp (-(1 / 2 : ℂ) * Complex.log ((c : ℂ) + starRingEnd ℂ t))) =
      starRingEnd ℂ ((unboundedBranchCutStart θ n).elim 1 fun c ↦
        Complex.exp (-(1 / 2 : ℂ) * Complex.log ((c : ℂ) + t))) := by
    cases hc : unboundedBranchCutStart θ n with
    | none => simp
    | some c =>
      have hslit := add_mem_slitPlane_of_notMem_Iic (c := c) fun hcut ↦ ht (by
        rw [integrandSingularSet_def, branchCutSegments_def, hc]; exact Or.inl (Or.inr hcut))
      simp only [Option.elim_some, ← Complex.exp_conj, map_mul, map_neg, map_div₀, map_one,
        map_ofNat, ← Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hslit)]
      simp [Complex.conj_ofReal]
  rw [branchCutIntegrand_def, branchCutIntegrand_def, hpair, hunb, map_mul, map_mul, map_mul]
  simp only [← Complex.exp_conj, map_sum, map_div₀, map_pow, map_mul, map_add,
    Complex.conj_ofReal, map_prod, map_inv₀, show (starRingEnd ℂ) (4 : ℂ) = 4 from map_ofNat _ 4]

/-- Schwarz reflection for `branchCutIntegrand θ n γ` away from the real axis (`t.im ≠ 0`). -/
theorem branchCutIntegrand_conj_of_im_ne_zero {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (n : Fin p → ℕ) (γ : Fin p → ℝ) {t : ℂ} (ht : t.im ≠ 0) :
    branchCutIntegrand θ n γ (starRingEnd ℂ t) = starRingEnd ℂ (branchCutIntegrand θ n γ t) :=
  branchCutIntegrand_conj hθ n γ (notMem_integrandSingularSet_of_im_ne_zero ht)

/-- Holomorphicity of `naiveIntegrand` on `{t : ℂ | ∀ i, -(θ i) < t.re}`. -/
theorem naiveIntegrand_differentiableOn {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℕ)
    (γ : ι → ℝ) :
    DifferentiableOn ℂ (naiveIntegrand θ n γ) {t : ℂ | ∀ i : ι, -(θ i) < t.re} := fun w hw ↦ by
  have hslit (i : ι) : (θ i : ℂ) + w ∈ Complex.slitPlane := Or.inl (by simp; linarith [hw i])
  have hne (i : ι) : (θ i : ℂ) + w ≠ 0 := Complex.slitPlane_ne_zero (hslit i)
  have hden : ∏ i : ι, ((θ i : ℂ) + w) ^ ((n i : ℂ) / 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl (hne i))
  have hprod : DifferentiableAt ℂ (fun x : ℂ ↦ ∏ i : ι, ((θ i : ℂ) + x) ^ ((n i : ℂ) / 2)) w :=
    DifferentiableAt.fun_finsetProd (𝕜 := ℂ) fun i _ ↦ ((differentiableAt_id (𝕜 := ℂ)).const_add
      (θ i : ℂ)).cpow_const (hslit i)
  exact (((differentiableAt_cexp_quad θ γ hne).div hprod hden).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (naiveIntegrand_def θ n γ))).differentiableWithinAt

/-! ### 3. Asymptotic and Left-Half-Plane Norm Bounds -/

private lemma norm_cexp_quad_le {ι : Type*} [Fintype ι] (θ γ : ι → ℝ) {r : ℝ} (hr : 0 < r)
    {t : ℂ} (ht : ∀ i : ι, r ≤ ‖(θ i : ℂ) + t‖) :
    ‖Complex.exp (∑ i : ι, ((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + t)))‖ ≤
      Real.exp (∑ i : ι, γ i ^ 2 / (4 * r)) := by
  rw [Complex.norm_exp, Complex.re_sum]
  refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun i _ ↦
    (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)).trans ?_)
  rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
    sq_abs]
  have := ht i; gcongr

/-- Uniform bound on `naiveIntegrand θ n γ t` when `∀ i, m ≤ θ i + t.re` (`m > 0`). -/
theorem norm_naiveIntegrand_le_of_re_ge {ι : Type*} [Fintype ι] (θ : ι → ℝ) (n : ι → ℕ)
    (γ : ι → ℝ) {m : ℝ} (hm : 0 < m) {t : ℂ} (ht : ∀ i : ι, m ≤ θ i + t.re) :
    ‖naiveIntegrand θ n γ t‖ ≤
      Real.exp (∑ i : ι, γ i ^ 2 / (4 * m)) * m ^ (-((∑ i : ι, (n i : ℝ)) / 2)) := by
  have hw_m (i : ι) : m ≤ ‖(θ i : ℂ) + t‖ :=
    (ht i).trans ((le_abs_self _).trans (by simpa using Complex.abs_re_le_norm ((θ i : ℂ) + t)))
  rw [naiveIntegrand_def, norm_div, Real.rpow_neg hm.le, ← div_eq_mul_inv]
  refine div_le_div₀ (Real.exp_pos _).le (norm_cexp_quad_le θ γ hm hw_m)
    (Real.rpow_pos_of_pos hm _) ?_
  rw [Finset.sum_div, Real.rpow_sum_of_pos hm, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.rpow_pos_of_pos hm _).le) fun i _ ↦ ?_
  rw [show ((n i : ℂ) / 2) = (((n i : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]
  exact Real.rpow_le_rpow hm.le (hw_m i) (by positivity)

/-- Exact modulus of `branchCutIntegrand θ n γ t` away from the real axis (`t.im ≠ 0`). -/
theorem norm_branchCutIntegrand_of_im_ne_zero {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ)
    (γ : Fin p → ℝ) {t : ℂ} (ht : t.im ≠ 0) :
    ‖branchCutIntegrand θ n γ t‖ =
      Real.exp (∑ i : Fin p, (((γ i : ℂ) ^ 2) / (4 * ((θ i : ℂ) + t))).re) *
        ∏ i : Fin p, ‖(θ i : ℂ) + t‖ ^ (-((n i : ℝ) / 2)) := by
  rw [branchCutIntegrand_eq_naiveIntegrand_of_im_ne_zero θ n γ ht, naiveIntegrand_def, norm_div,
    Complex.norm_exp, Complex.re_sum, div_eq_mul_inv, norm_prod, ← Finset.prod_inv_distrib]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ ↦ ?_)
  rw [show ((n i : ℂ) / 2) = (((n i : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real,
    Real.rpow_neg (norm_nonneg _)]

/-- Uniform bound on `branchCutIntegrand` when `t.im ≠ 0` and `∀ i, r ≤ ‖(θ i : ℂ) + t‖`. -/
theorem norm_branchCutIntegrand_le_of_norm_add_ge {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ)
    (γ : Fin p → ℝ) {r : ℝ} (hr : 0 < r) {t : ℂ} (ht_im : t.im ≠ 0)
    (ht : ∀ i : Fin p, r ≤ ‖(θ i : ℂ) + t‖) :
    ‖branchCutIntegrand θ n γ t‖ ≤
      Real.exp (∑ i : Fin p, γ i ^ 2 / (4 * r)) * r ^ (-((∑ i : Fin p, (n i : ℝ)) / 2)) := by
  rw [norm_branchCutIntegrand_of_im_ne_zero θ n γ ht_im, ← Complex.re_sum, ← Complex.norm_exp]
  refine mul_le_mul (norm_cexp_quad_le θ γ hr ht) ?_
    (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Real.exp_pos _).le
  rw [Real.rpow_neg hr.le, Finset.sum_div, Real.rpow_sum_of_pos hr, ← Finset.prod_inv_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) fun i _ ↦ ?_
  rw [← Real.rpow_neg hr.le]
  exact Real.rpow_le_rpow_of_nonpos hr (ht i) (neg_nonpos.mpr (by positivity))

/-- Uniform horizontal bound on `branchCutIntegrand θ n γ t` for `0 < H ≤ |t.im|`. -/
theorem norm_branchCutIntegrand_le {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) (γ : Fin p → ℝ)
    {H : ℝ} (hH : 0 < H) {t : ℂ} (ht : H ≤ |t.im|) :
    ‖branchCutIntegrand θ n γ t‖ ≤
      Real.exp (∑ i : Fin p, γ i ^ 2 / (4 * H)) * H ^ (-((∑ i : Fin p, (n i : ℝ)) / 2)) :=
  norm_branchCutIntegrand_le_of_norm_add_ge θ n γ hH (fun h ↦ by simp [h] at ht; linarith)
    fun i ↦ ht.trans (by simpa using Complex.abs_im_le_norm ((θ i : ℂ) + t))

/-- Simplified `H ^ (-1/2)` decay bound on `branchCutIntegrand` for `1 ≤ ∑ i, n i` and `1 ≤ H`. -/
theorem norm_branchCutIntegrand_le_inv_sqrt {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ)
    (γ : Fin p → ℝ) (hn : 1 ≤ ∑ i : Fin p, n i) {H : ℝ} (hH : 1 ≤ H) {t : ℂ}
    (ht : H ≤ |t.im|) :
    ‖branchCutIntegrand θ n γ t‖ ≤ Real.exp (∑ i : Fin p, γ i ^ 2 / 4) * H ^ (-(1 / 2 : ℝ)) := by
  have h1 : (1 : ℝ) ≤ ∑ i : Fin p, (n i : ℝ) := by exact_mod_cast hn
  exact (norm_branchCutIntegrand_le θ n γ (zero_lt_one.trans_le hH) ht).trans (mul_le_mul
    (Real.exp_le_exp.mpr (Finset.sum_le_sum fun i _ ↦ div_le_div_of_nonneg_left (sq_nonneg _)
      zero_lt_four (by linarith)))
    (Real.rpow_le_rpow_of_exponent_le hH (by linarith)) (by positivity) (Real.exp_pos _).le)

/-- Uniform bound on `branchCutIntegrand` in the far-left half-plane `∀ i, t.re ≤ -(θ i) - 1`. -/
theorem norm_branchCutIntegrand_le_of_re_le {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ)
    (γ : Fin p → ℝ) {t : ℂ} (hre : ∀ i : Fin p, t.re ≤ -(θ i) - 1) :
    ‖branchCutIntegrand θ n γ t‖ ≤ Real.exp (∑ i : Fin p, γ i ^ 2 / 4) := by
  have hw1 (i : Fin p) : 1 ≤ ‖(θ i : ℂ) + t‖ :=
    (show 1 ≤ |θ i + t.re| by rw [abs_of_neg (by linarith [hre i])]; linarith [hre i]).trans
      (by simpa using Complex.abs_re_le_norm ((θ i : ℂ) + t))
  by_cases him0 : t.im = 0
  · rw [branchCutIntegrand_def, norm_mul, norm_mul, norm_mul, finiteBranchCutPairs_def,
      List.map_map]
    have hpow : ‖∏ i : Fin p, (((θ i : ℂ) + t) ^ (n i / 2 : ℕ))⁻¹‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ by
        rw [norm_inv, norm_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (hw1 i))
    have hq1 (q : Fin p × Fin p) : ‖pairInvSqrt (θ q.1) (θ q.2) t‖ ≤ 1 := by
      refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [← norm_pow, pairInvSqrt_sq_of_slit
        (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith [hre q.1])
        (fun h ↦ by have := congrArg Complex.re h; simp at this; linarith [hre q.2]) (by
          rw [show t = (t.re : ℂ) from Complex.ext rfl him0, ← Complex.ofReal_add,
            ← Complex.ofReal_add, ← Complex.ofReal_div]
          exact Complex.ofReal_mem_slitPlane.mpr (div_pos_of_neg_of_neg
            (by linarith [hre q.1]) (by linarith [hre q.2]))), norm_inv, norm_mul, one_pow]
      exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (hw1 q.1) (hw1 q.2))
    have hpair : ∀ L : List (Fin p × Fin p),
        ‖(L.map fun q ↦ pairInvSqrt (θ q.1) (θ q.2) t).prod‖ ≤ 1 := List.rec (by simp)
      fun q _ ih ↦ by simpa [norm_mul] using
        (mul_le_mul (hq1 q) ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hunb : ‖(unboundedBranchCutStart θ n).elim 1 fun c ↦
        Complex.exp (-(1 / 2 : ℂ) * Complex.log ((c : ℂ) + t))‖ ≤ 1 := by
      cases hc : unboundedBranchCutStart θ n with
      | none => simp
      | some c =>
        rw [unboundedBranchCutStart_def, Option.map_eq_some_iff] at hc; rcases hc with ⟨k, _, rfl⟩
        rw [Option.elim_some, Complex.norm_exp, Real.exp_le_one_iff, show (-(1 / 2 : ℂ) *
          Complex.log ((θ k : ℂ) + t)).re = -(1 / 2 : ℝ) * Real.log ‖(θ k : ℂ) + t‖ from by
          simp [Complex.log_re] ]
        exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.log_nonneg (hw1 k))
    have hexp := norm_cexp_quad_le θ γ zero_lt_one hw1; simp only [mul_one] at hexp
    exact (mul_le_mul (mul_le_mul (mul_le_mul hexp hpow (norm_nonneg _) (Real.exp_pos _).le)
      (hpair _) (norm_nonneg _) (by positivity)) hunb (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  · simpa only [mul_one, Real.one_rpow] using
      norm_branchCutIntegrand_le_of_norm_add_ge θ n γ zero_lt_one him0 hw1

/-- Exponential decay bound on `branchCutIntegrand θ n γ t * Complex.exp (s * t)` for
`t.re ≤ -M`. -/
theorem norm_branchCutIntegrand_mul_cexp_le_of_re_le {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ)
    (γ : Fin p → ℝ) {s M : ℝ} (hs : 0 ≤ s) (hM : ∀ i : Fin p, θ i + 1 ≤ M) {t : ℂ}
    (htM : t.re ≤ -M) :
    ‖branchCutIntegrand θ n γ t * Complex.exp ((s : ℂ) * t)‖ ≤
      Real.exp (∑ i : Fin p, γ i ^ 2 / 4) * Real.exp (-s * M) := by
  rw [norm_mul, Complex.norm_exp, show ((s : ℂ) * t).re = s * t.re by simp]
  exact mul_le_mul (norm_branchCutIntegrand_le_of_re_le θ n γ fun i ↦ by linarith [hM i])
    (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (Real.exp_pos _).le




/-! ### 4. TauCeti Contour Cycles (`rectCycle`, Type-1 Poles, Finite Cuts, 3-Rectangles) -/

section Cycles
open TauCeti.Contour

/-- Counterclockwise contour cycle around `Complex.Rectangle z w`. -/
def rectCycle (z w : ℂ) : Cycle :=
  FreeAbelianGroup.of (PiecewiseC1ClosedCurve.of (Complex.rectBoundary z w)
    (Complex.isPiecewiseC1On_rectBoundary z w)
    (by rw [Complex.rectBoundary_zero, Complex.rectBoundary_four]))

/-- The trace of `rectCycle z w` is `frontier (Complex.Rectangle z w)`. -/
@[simp] theorem trace_rectCycle (z w : ℂ) :
    Cycle.trace (rectCycle z w) = frontier (Complex.Rectangle z w) := by
  rw [rectCycle, Cycle.trace_of_raw, uIcc_of_le (by norm_num), Complex.image_rectBoundary]

/-- Containment of `rectCycle z w` in `Ω` reduces to frontier containment. -/
theorem isIn_rectCycle_iff {z w : ℂ} {Ω : Set ℂ} :
    Cycle.IsIn (rectCycle z w) Ω ↔ frontier (Complex.Rectangle z w) ⊆ Ω := by
  rw [Cycle.isIn_iff, trace_rectCycle]

/-- Explicit edge-integral expansion for `rectCycle z w`. -/
theorem integral_rectCycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z w : ℂ} {f : ℂ → E} (hf : ContinuousOn f (frontier (Complex.Rectangle z w))) :
    Cycle.integral f (rectCycle z w) =
      (∫ x : ℝ in z.re..w.re, f (x + z.im * Complex.I)) -
        (∫ x : ℝ in z.re..w.re, f (x + w.im * Complex.I)) +
        Complex.I • (∫ y : ℝ in z.im..w.im, f (w.re + y * Complex.I)) -
        Complex.I • (∫ y : ℝ in z.im..w.im, f (z.re + y * Complex.I)) := by
  rw [rectCycle, Cycle.integral_of_raw, Complex.integral_rectBoundary hf]

/-- Winding number `1` inside the open rectangle `Ioo z.re w.re ×ℂ Ioo z.im w.im`. -/
theorem windingNumber_rectCycle_eq_one {z w p : ℂ} (hp : p ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    Cycle.windingNumber p (rectCycle z w) = 1 := by
  rw [rectCycle, Cycle.windingNumber_of_raw, windingNumber_rectBoundary_eq_one hp]

/-- Winding number `0` outside the closed rectangle `Complex.Rectangle z w`. -/
theorem windingNumber_rectCycle_eq_zero {z w p : ℂ} (hp : p ∉ Complex.Rectangle z w) :
    Cycle.windingNumber p (rectCycle z w) = 0 := by
  rw [rectCycle, Cycle.windingNumber_of_raw, windingNumber_rectBoundary_eq_zero hp]

/-- Null-homology of `rectCycle z w` in any set containing `Complex.Rectangle z w`. -/
theorem isNullHomologous_rectCycle {z w : ℂ} {U : Set ℂ} (hU : Complex.Rectangle z w ⊆ U) :
    Cycle.IsNullHomologous (rectCycle z w) U := by
  rw [rectCycle, Cycle.isNullHomologous_of_raw_iff]; exact isNullHomologous_rectBoundary hU

/-- Null-homology of `rectCycle z w` in `Set.univ`. -/
theorem isNullHomologous_rectCycle_univ (z w : ℂ) : Cycle.IsNullHomologous (rectCycle z w) univ :=
  Cycle.isNullHomologous_univ _

/-- Null-homology of `circleCycle c r` in any set containing `closedBall c r`. -/
theorem isNullHomologous_circleCycle {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {U : Set ℂ}
    (hU : closedBall c r ⊆ U) : Cycle.IsNullHomologous (circleCycle c r) U :=
  Cycle.isNullHomologous_iff.mpr fun _ hz ↦ Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr
    (lt_of_not_ge fun hle ↦ hz (hU (mem_closedBall.mpr hle)))

/-- Small counterclockwise circular cycles around each Type-1 even pole `-(θ j)`. -/
def typeOnePoleCycles {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) (r : ℝ) : List Cycle :=
  (typeOnePoles θ n).map fun c : ℝ ↦ circleCycle (-(c : ℂ)) r
/-- Unfolding lemma for `typeOnePoleCycles`. -/
theorem typeOnePoleCycles_def {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) (r : ℝ) :
    typeOnePoleCycles θ n r = (typeOnePoles θ n).map fun c : ℝ ↦ circleCycle (-(c : ℂ)) r := by
  rw [typeOnePoleCycles]

/-- Sum of `typeOnePoleCycles θ n r`. -/
def typeOnePoleCycleSum {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) (r : ℝ) : Cycle :=
  (typeOnePoleCycles θ n r).sum
/-- Unfolding lemma for `typeOnePoleCycleSum`. -/
theorem typeOnePoleCycleSum_def {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) (r : ℝ) :
    typeOnePoleCycleSum θ n r = (typeOnePoleCycles θ n r).sum := by rw [typeOnePoleCycleSum]

/-- Small rectangular cycles enclosing each bounded branch cut `[-ab.2, -ab.1]`. -/
def finiteCutCycles {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) (δ ν : ℝ) : List Cycle :=
  (finiteBranchCutPairs θ n).map fun ab ↦
    rectCycle (((-ab.2 - δ : ℝ) : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I)
      (((-ab.1 + δ : ℝ) : ℂ) + (ν : ℂ) * Complex.I)
/-- Unfolding lemma for `finiteCutCycles`. -/
theorem finiteCutCycles_def {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) (δ ν : ℝ) :
    finiteCutCycles θ n δ ν = (finiteBranchCutPairs θ n).map fun ab ↦
      rectCycle (((-ab.2 - δ : ℝ) : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I)
        (((-ab.1 + δ : ℝ) : ℂ) + (ν : ℂ) * Complex.I) := by rw [finiteCutCycles]

/-- Sum of `finiteCutCycles θ n δ ν`. -/
def finiteCutCycleSum {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) (δ ν : ℝ) : Cycle :=
  (finiteCutCycles θ n δ ν).sum
/-- Unfolding lemma for `finiteCutCycleSum`. -/
theorem finiteCutCycleSum_def {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) (δ ν : ℝ) :
    finiteCutCycleSum θ n δ ν = (finiteCutCycles θ n δ ν).sum := by rw [finiteCutCycleSum]

/-- Unbounded branch-cut ray `(-∞, -θ_last]`, or `∅` when `(oddIndices n).length` is even. -/
def unboundedBranchCutSet {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) : Set ℂ :=
  (unboundedBranchCutStart θ n).elim ∅ fun c ↦ ((↑) : ℝ → ℂ) '' Iic (-c)
/-- Unfolding lemma for `unboundedBranchCutSet`. -/
theorem unboundedBranchCutSet_def {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) :
    unboundedBranchCutSet θ n =
      (unboundedBranchCutStart θ n).elim ∅ fun c ↦ ((↑) : ℝ → ℂ) '' Iic (-c) := by
  rw [unboundedBranchCutSet]

/-- If `(oddIndices n).length` is even, `unboundedBranchCutSet θ n` is empty. -/
theorem even_oddIndices_unboundedBranchCutSet_empty {p : ℕ} (θ : Fin p → ℝ) {n : Fin p → ℕ}
    (heven : Even (oddIndices n).length) : unboundedBranchCutSet θ n = ∅ := by
  rw [unboundedBranchCutSet_def, unboundedBranchCutStart_def,
    (oddTail_eq_none_iff (oddIndices n)).mpr heven]; rfl

/-- Integral of `f` over `typeOnePoleCycleSum θ n r` as a sum of circle contour integrals. -/
theorem integral_typeOnePoleCycleSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) (r : ℝ) (f : ℂ → E) :
    Cycle.integral f (typeOnePoleCycleSum θ n r) =
      ((typeOnePoles θ n).map fun c : ℝ ↦ ∮ z in C(-(c : ℂ), r), f z).sum := by
  rw [typeOnePoleCycleSum_def, typeOnePoleCycles_def, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun _ _ ↦ Cycle.integral_circleCycle f _ r)

private lemma mem_rect_coords {x₁ x₂ y₁ y₂ : ℝ} {z : ℂ} :
    z ∈ Complex.Rectangle ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I)
      ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I) ↔ z.re ∈ [[x₁, x₂]] ∧ z.im ∈ [[y₁, y₂]] := by
  simp [Complex.Rectangle, Complex.mem_reProdIm]
private lemma mem_frontier_rect_coords {x₁ x₂ y₁ y₂ : ℝ} {z : ℂ} :
    z ∈ frontier (Complex.Rectangle ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I)
      ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I)) ↔
      (z.re ∈ [[x₁, x₂]] ∧ (z.im = y₁ ∨ z.im = y₂)) ∨
        ((z.re = x₁ ∨ z.re = x₂) ∧ z.im ∈ [[y₁, y₂]]) := by
  rw [Complex.frontier_rectangle]; simp [Complex.mem_reProdIm]
private lemma mem_Ioo_rect_coords {x₁ x₂ y₁ y₂ : ℝ} {z : ℂ} :
    z ∈ Ioo ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I).re ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I).re ×ℂ
      Ioo ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I).im ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I).im ↔
      z.re ∈ Ioo x₁ x₂ ∧ z.im ∈ Ioo y₁ y₂ := by simp [Complex.mem_reProdIm]
private lemma mem_typeOnePoles_iff {p : ℕ} {θ : Fin p → ℝ} {n : Fin p → ℕ} {c : ℝ} :
    c ∈ typeOnePoles θ n ↔ ∃ j : Fin p, isTypeOneEven n j ∧ θ j = c := by
  simp [typeOnePoles_def, mem_evenIndices_iff, isTypeOneEven_def]
private lemma mem_unboundedBranchCutSet_iff {p : ℕ} {θ : Fin p → ℝ} {n : Fin p → ℕ} {z : ℂ} :
    z ∈ unboundedBranchCutSet θ n ↔
      ∃ k : Fin p, oddTail (oddIndices n) = some k ∧ ∃ x ≤ -θ k, (x : ℂ) = z := by
  rw [unboundedBranchCutSet_def, unboundedBranchCutStart_def]
  cases hk : oddTail (oddIndices n) with
  | none => simp
  | some k =>
    simp only [Option.map_some, Option.elim_some, mem_image, mem_Iic]
    exact ⟨fun ⟨x, hx, e⟩ ↦ ⟨k, rfl, x, hx, e⟩,
      fun ⟨_, hk', x, hx, e⟩ ↦ ⟨x, Option.some.inj hk' ▸ hx, e⟩⟩
private lemma isTypeOneEven_sep {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {n : Fin p → ℕ} {j : Fin p} (hj : isTypeOneEven n j) :
    (∀ q ∈ pairAdjacent (oddIndices n), j < q.1 ∨ q.2 < j) ∧
      (∀ k, oddTail (oddIndices n) = some k → j < k) ∧
      -(θ j : ℂ) ∉ branchCutSegments θ n := by
  rw [isTypeOneEven_def] at hj
  have hjnot : j ∉ oddIndices n := by rw [mem_oddIndices_iff, Nat.not_odd_iff_even]; exact hj.1
  have hno := Nat.not_odd_iff_even.mpr hj.2
  rw [odd_countP_lt_iff (pairwise_oddIndices n) hjnot, not_or, not_exists, not_exists] at hno
  have h1 (q) (hq : q ∈ pairAdjacent (oddIndices n)) : j < q.1 ∨ q.2 < j := by
    have hm := pairAdjacent_mem_lt (pairwise_oddIndices n) hq
    exact (lt_or_gt_of_ne fun h ↦ by subst h; exact hjnot hm.1).elim Or.inl fun h ↦
      (lt_or_gt_of_ne fun h' ↦ by subst h'; exact hjnot hm.2.1).elim
        (fun h2 ↦ absurd ⟨hq, h, h2⟩ (hno.1 q)) Or.inr
  have h2 (k) (hk : oddTail (oddIndices n) = some k) : j < k :=
    lt_of_le_of_ne (not_lt.mp fun hlt ↦ hno.2 k ⟨hk, hlt⟩)
      fun h ↦ by subst h; exact hjnot (mem_of_oddTail_eq_some hk)
  refine ⟨h1, h2, fun hseg ↦ ?_⟩
  rw [branchCutSegments_def] at hseg; rcases hseg with hfin | hunb
  · rcases mem_iUnion₂.mp hfin with ⟨_, hab, x, hx, hxz⟩
    rw [finiteBranchCutPairs_def, List.mem_map] at hab; rcases hab with ⟨q, hq, rfl⟩
    have := Complex.ofReal_inj.mp (by simpa using hxz : (x : ℂ) = (-θ j : ℝ))
    rcases h1 q hq with h | h <;> have := hθ h <;> linarith [hx.1, hx.2]
  · rcases mem_unboundedBranchCutSet_iff.mp ((unboundedBranchCutSet_def θ n).symm ▸ hunb) with
      ⟨k, hk, _, hx, hxz⟩
    have := Complex.ofReal_inj.mp (by simpa using hxz : (_ : ℂ) = (-θ j : ℝ))
    have := hθ (h2 k hk); linarith
private lemma mem_integrandSingularSet_cases {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {n : Fin p → ℕ} {z : ℂ} (hz : z ∈ integrandSingularSet θ n) :
    (∃ q ∈ pairAdjacent (oddIndices n), z ∈ ((↑) : ℝ → ℂ) '' Icc (-θ q.2) (-θ q.1)) ∨
      z ∈ unboundedBranchCutSet θ n ∨ (∃ j : Fin p, isTypeOneEven n j ∧ z = -(θ j : ℂ)) := by
  rw [integrandSingularSet_def, branchCutSegments_def] at hz
  rcases hz with (hfin | hunb) | ⟨i, rfl⟩
  · rcases mem_iUnion₂.mp hfin with ⟨_, hab, hmem⟩
    rw [finiteBranchCutPairs_def, List.mem_map] at hab; rcases hab with ⟨q, hq, rfl⟩
    exact Or.inl ⟨q, hq, hmem⟩
  · exact Or.inr (Or.inl ((unboundedBranchCutSet_def θ n).symm ▸ hunb))
  · by_cases hodd : Odd (n i)
    · rcases mem_pairAdjacent_or_oddTail ((mem_oddIndices_iff n i).mpr hodd) with
          ⟨q, hq, hq'⟩ | hk
      · have hlt := hθ (pairAdjacent_mem_lt (pairwise_oddIndices n) hq).2.2
        refine Or.inl ⟨q, hq, -θ i, ?_, Complex.ofReal_neg _⟩
        rcases hq' with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
      · exact Or.inr (Or.inl (mem_unboundedBranchCutSet_iff.mpr
          ⟨i, hk, -θ i, le_rfl, Complex.ofReal_neg _⟩))
    · rcases isTypeOneEven_or_isTypeTwoEven (Nat.not_odd_iff_even.mp hodd) with ht1 | ht2
      · exact Or.inr (Or.inr ⟨i, ht1, rfl⟩)
      · rcases (odd_countP_lt_iff (pairwise_oddIndices n) (by
          rw [mem_oddIndices_iff]; exact hodd)).mp (isTypeTwoEven_def n i |>.mp ht2).2 with
            ⟨q, hq, h1, h2⟩ | ⟨k, hk, hlt⟩
        · exact Or.inl ⟨q, hq, -θ i, ⟨by linarith [hθ h2], by linarith [hθ h1]⟩,
            Complex.ofReal_neg _⟩
        · exact Or.inr (Or.inl (mem_unboundedBranchCutSet_iff.mpr
            ⟨k, hk, -θ i, by linarith [hθ hlt], Complex.ofReal_neg _⟩))
private lemma isIn_list_sum : ∀ {L : List Cycle} {Ω : Set ℂ},
    (∀ C ∈ L, Cycle.IsIn C Ω) → Cycle.IsIn L.sum Ω
  | [], _, _ => Cycle.IsIn.zero _
  | C :: _, _, h => (h C (by simp)).add (isIn_list_sum fun D hD ↦ h D (by simp [hD]))
private lemma isNullHomologous_list_sum : ∀ {L : List Cycle} {U : Set ℂ},
    (∀ C ∈ L, Cycle.IsNullHomologous C U) → Cycle.IsNullHomologous L.sum U
  | [], _, _ => Cycle.IsNullHomologous.zero _
  | C :: _, _, h => (h C (by simp)).add (isNullHomologous_list_sum fun D hD ↦ h D (by simp [hD]))
private lemma dist_of_typeOnePole_ge {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {n : Fin p → ℕ} {r : ℝ} (hr : ∀ i j : Fin p, i ≠ j → r < |θ i - θ j|)
    {j : Fin p} (hj : isTypeOneEven n j) {z : ℂ} (hz : z ∈ integrandSingularSet θ n)
    (hzj : z ≠ -(θ j : ℂ)) : r < dist z (-(θ j : ℂ)) := by
  have hdist (x a : ℝ) : dist (x : ℂ) (-(a : ℂ)) = |x + a| := by
    rw [Complex.dist_eq, sub_neg_eq_add, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs]
  have hsep {a b : Fin p} (hab : a < b) : r < θ b - θ a := by
    have := hr a b hab.ne; rw [abs_of_neg (sub_neg.mpr (hθ hab))] at this; linarith
  rcases mem_integrandSingularSet_cases hθ hz with ⟨q, hq, x, hx, rfl⟩ | hunb | ⟨k, _, rfl⟩
  · rw [hdist]; rcases (isTypeOneEven_sep hθ hj).1 q hq with hlt | hlt
    · have := hsep hlt; rw [abs_of_neg (by linarith [hx.2, hθ hlt])]; linarith [hx.2]
    · have := hsep hlt; rw [abs_of_pos (by linarith [hx.1, hθ hlt])]; linarith [hx.1]
  · rcases mem_unboundedBranchCutSet_iff.mp hunb with ⟨k, hk, _, hx, rfl⟩
    have hlt := (isTypeOneEven_sep hθ hj).2.1 k hk
    have := hsep hlt; rw [hdist, abs_of_neg (by linarith [hθ hlt])]; linarith
  · have := hr k j fun h ↦ hzj (by simp [h])
    rwa [Complex.dist_eq, neg_sub_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_sub_comm]
private lemma notMem_finiteCutRect_of_ne {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {n : Fin p → ℕ} {δ ν : ℝ} (hδ0 : 0 < δ) (hδ : ∀ i j : Fin p, i ≠ j → δ < |θ i - θ j|)
    {q : Fin p × Fin p} (hq : q ∈ pairAdjacent (oddIndices n)) {z : ℂ}
    (hz : z ∈ integrandSingularSet θ n) (hzq : z ∉ ((↑) : ℝ → ℂ) '' Icc (-θ q.2) (-θ q.1)) :
    z ∉ Complex.Rectangle (((-θ q.2 - δ : ℝ) : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I)
      (((-θ q.1 + δ : ℝ) : ℂ) + (ν : ℂ) * Complex.I) := by
  have hsep {a b : Fin p} (hab : a < b) : θ a + δ < θ b := by
    have := hδ a b hab.ne; rw [abs_of_neg (sub_neg.mpr (hθ hab))] at this; linarith
  rw [mem_rect_coords, uIcc_of_le (by linarith [hθ (pairAdjacent_mem_lt
    (pairwise_oddIndices n) hq).2.2])]
  intro ⟨hre, _⟩
  rcases mem_integrandSingularSet_cases hθ hz with ⟨q', hq', x, hx, rfl⟩ | hunb | ⟨j, hj, rfl⟩
  · by_cases hqq : q' = q
    · subst hqq; exact hzq ⟨x, hx, rfl⟩
    · rcases pairAdjacent_lt_or_gt_mem (pairwise_oddIndices n) hq' hq hqq with hlt | hlt <;>
        [have := hsep hlt; have := hsep hlt] <;> simp only [Complex.ofReal_re, mem_Icc] at hre <;>
        linarith [hx.1, hx.2]
  · rcases mem_unboundedBranchCutSet_iff.mp hunb with ⟨k, hk, _, _, rfl⟩
    have := hsep (pairAdjacent_lt_oddTail (pairwise_oddIndices n) hk hq)
    simp only [Complex.ofReal_re, mem_Icc] at hre; linarith
  · rcases (isTypeOneEven_sep hθ hj).1 q hq with hlt | hlt <;>
      [have := hsep hlt; have := hsep hlt] <;>
      simp only [Complex.neg_re, Complex.ofReal_re, mem_Icc] at hre <;> linarith

/-- Containment of `typeOnePoleCycleSum θ n r` inside `(integrandSingularSet θ n)ᶜ`. -/
theorem isIn_typeOnePoleCycleSum {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ) (n : Fin p → ℕ)
    {r : ℝ} (hr0 : 0 < r) (hr : ∀ i j : Fin p, i ≠ j → r < |θ i - θ j|) :
    Cycle.IsIn (typeOnePoleCycleSum θ n r) ((integrandSingularSet θ n)ᶜ) := by
  rw [typeOnePoleCycleSum_def]; refine isIn_list_sum fun C hC ↦ ?_
  rw [typeOnePoleCycles_def, List.mem_map] at hC; rcases hC with ⟨c, hc, rfl⟩
  rcases mem_typeOnePoles_iff.mp hc with ⟨j, hj, rfl⟩
  rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hr0]
  intro z hz hzs; rw [mem_sphere] at hz
  by_cases hzj : z = -(θ j : ℂ)
  · simp only [hzj, dist_self] at hz; exact absurd hz hr0.ne
  · exact absurd (hz ▸ dist_of_typeOnePole_ge hθ hr hj hzs hzj) (lt_irrefl r)

/-- Containment of `finiteCutCycleSum θ n δ ν` inside `(integrandSingularSet θ n)ᶜ`. -/
theorem isIn_finiteCutCycleSum {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ) (n : Fin p → ℕ)
    {δ ν : ℝ} (hδ0 : 0 < δ) (hδ : ∀ i j : Fin p, i ≠ j → δ < |θ i - θ j|) (hν : 0 < ν) :
    Cycle.IsIn (finiteCutCycleSum θ n δ ν) ((integrandSingularSet θ n)ᶜ) := by
  rw [finiteCutCycleSum_def]; refine isIn_list_sum fun C hC ↦ ?_
  rw [finiteCutCycles_def, List.mem_map] at hC; rcases hC with ⟨ab, hab, rfl⟩
  rw [finiteBranchCutPairs_def, List.mem_map] at hab; rcases hab with ⟨q, hq, rfl⟩
  rw [isIn_rectCycle_iff]; intro z hz hzs
  have him : z.im = 0 := by_contra fun h ↦ notMem_integrandSingularSet_of_im_ne_zero h hzs
  rw [mem_frontier_rect_coords] at hz; rcases hz with ⟨_, him_eq⟩ | ⟨hre_eq, _⟩
  · rcases him_eq with h1 | h1 <;> linarith
  · refine notMem_finiteCutRect_of_ne (ν := ν) hθ hδ0 hδ hq hzs (fun ⟨x, hx, hxz⟩ ↦ ?_) ?_
    · have : z.re = x := by rw [← hxz]; simp
      rcases hre_eq with h1 | h1 <;> linarith [hx.1, hx.2]
    · have hlt := hθ (pairAdjacent_mem_lt (pairwise_oddIndices n) hq).2.2
      rw [mem_rect_coords, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨hre_eq.elim (fun h ↦ ⟨by linarith, by linarith⟩) fun h ↦ ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩⟩

/-- Containment of `finiteCutCycleSum + typeOnePoleCycleSum` in `(integrandSingularSet θ n)ᶜ`. -/
theorem isIn_sum_cycles {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ) (n : Fin p → ℕ)
    {r δ ν : ℝ} (hr0 : 0 < r) (hr : ∀ i j : Fin p, i ≠ j → r < |θ i - θ j|)
    (hδ0 : 0 < δ) (hδ : ∀ i j : Fin p, i ≠ j → δ < |θ i - θ j|) (hν : 0 < ν) :
    Cycle.IsIn (finiteCutCycleSum θ n δ ν + typeOnePoleCycleSum θ n r)
      ((integrandSingularSet θ n)ᶜ) :=
  (isIn_finiteCutCycleSum hθ n hδ0 hδ hν).add (isIn_typeOnePoleCycleSum hθ n hr0 hr)

/-- Null-homology of `finiteCutCycleSum + typeOnePoleCycleSum` in `{t : ℂ | t.re < B}`. -/
theorem isNullHomologous_sum_cycles_of_re_lt {p : ℕ} {θ : Fin p → ℝ} (n : Fin p → ℕ)
    {r δ ν B : ℝ} (hr0 : 0 ≤ r) (hrB : ∀ i : Fin p, -(θ i) + r < B)
    (hδ0 : 0 ≤ δ) (hδB : ∀ i : Fin p, -(θ i) + δ < B) :
    Cycle.IsNullHomologous
      (finiteCutCycleSum θ n δ ν + typeOnePoleCycleSum θ n r) {t : ℂ | t.re < B} := by
  rw [finiteCutCycleSum_def, typeOnePoleCycleSum_def]
  refine Cycle.IsNullHomologous.add (isNullHomologous_list_sum fun C hC ↦ ?_)
    (isNullHomologous_list_sum fun C hC ↦ ?_)
  · rw [finiteCutCycles_def, List.mem_map] at hC; rcases hC with ⟨_, hab, rfl⟩
    rw [finiteBranchCutPairs_def, List.mem_map] at hab; rcases hab with ⟨q, _, rfl⟩
    refine isNullHomologous_rectCycle fun z hz ↦ ?_; change z.re < B
    rcases mem_uIcc.mp (mem_rect_coords.mp hz).1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      linarith [hδB q.1, hδB q.2]
  · rw [typeOnePoleCycles_def, List.mem_map] at hC; rcases hC with ⟨_, hc, rfl⟩
    rcases mem_typeOnePoles_iff.mp hc with ⟨j, _, rfl⟩
    refine isNullHomologous_circleCycle hr0 fun z hz ↦ ?_; change z.re < B
    have := (Complex.re_le_norm (z - -(θ j : ℂ))).trans
      (Complex.dist_eq z _ ▸ mem_closedBall.mp hz)
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at this; linarith [hrB j]

/-- Null-homology of `finiteCutCycleSum + typeOnePoleCycleSum` in `Set.univ`. -/
theorem isNullHomologous_sum_cycles_univ {p : ℕ} (θ : Fin p → ℝ) (n : Fin p → ℕ) (r δ ν : ℝ) :
    Cycle.IsNullHomologous (finiteCutCycleSum θ n δ ν + typeOnePoleCycleSum θ n r) univ :=
  Cycle.isNullHomologous_univ _

private lemma list_sum_eq_one_of_unique {α : Type*} (f : α → ℂ) {a : α} :
    ∀ {L : List α}, L.Nodup → a ∈ L → f a = 1 → (∀ b ∈ L, b ≠ a → f b = 0) →
      (L.map f).sum = 1
  | [], _, ha, _, _ => by simp at ha
  | x :: _, hnd, ha, hfa, hf0 => by
    rcases List.nodup_cons.mp hnd with ⟨hx, hnd'⟩
    rcases List.mem_cons.mp ha with rfl | hmem
    · rw [List.map_cons, List.sum_cons, hfa, List.sum_eq_zero fun v hv ↦
        let ⟨b, hb, hbv⟩ := List.mem_map.mp hv; hbv ▸ hf0 b (by simp [hb]) fun h ↦ hx (h ▸ hb),
        add_zero]
    · rw [List.map_cons, List.sum_cons, hf0 x (by simp) fun h ↦ hx (h ▸ hmem), zero_add]
      exact list_sum_eq_one_of_unique f hnd' hmem hfa fun b hb ↦ hf0 b (by simp [hb])
private lemma windingNumber_finiteCutSum_eq_zero {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {n : Fin p → ℕ} {δ ν : ℝ} (hδ0 : 0 < δ) (hδ : ∀ i j : Fin p, i ≠ j → δ < |θ i - θ j|)
    {z : ℂ} (hz : z ∈ integrandSingularSet θ n)
    (hnot : ∀ q ∈ pairAdjacent (oddIndices n), z ∉ ((↑) : ℝ → ℂ) '' Icc (-θ q.2) (-θ q.1)) :
    Cycle.windingNumber z (finiteCutCycleSum θ n δ ν) = 0 := by
  rw [finiteCutCycleSum_def, map_list_sum, finiteCutCycles_def, List.map_map]
  exact List.sum_eq_zero fun v hv ↦ by
    rcases List.mem_map.mp hv with ⟨_, hab, rfl⟩
    rw [finiteBranchCutPairs_def, List.mem_map] at hab; rcases hab with ⟨q, hq, rfl⟩
    exact windingNumber_rectCycle_eq_zero (notMem_finiteCutRect_of_ne hθ hδ0 hδ hq hz (hnot q hq))
private lemma windingNumber_typeOnePoleSum_eq_zero {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {n : Fin p → ℕ} {r : ℝ} (hr0 : 0 < r) (hr : ∀ i j : Fin p, i ≠ j → r < |θ i - θ j|)
    {z : ℂ} (hz : z ∈ integrandSingularSet θ n)
    (hnot : ∀ j : Fin p, isTypeOneEven n j → z ≠ -(θ j : ℂ)) :
    Cycle.windingNumber z (typeOnePoleCycleSum θ n r) = 0 := by
  rw [typeOnePoleCycleSum_def, map_list_sum, typeOnePoleCycles_def, List.map_map]
  exact List.sum_eq_zero fun v hv ↦ by
    rcases List.mem_map.mp hv with ⟨_, hc, rfl⟩
    rcases mem_typeOnePoles_iff.mp hc with ⟨j, hj, rfl⟩
    exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr0.le
      (dist_of_typeOnePole_ge hθ hr hj hz (hnot j hj))

/-- Winding number `1` of `finiteCutCycleSum + typeOnePoleCycleSum` around every bounded
singular point `z ∈ integrandSingularSet θ n \ unboundedBranchCutSet θ n`. -/
theorem windingNumber_sum_cycles_eq_one {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (n : Fin p → ℕ) {r δ ν : ℝ} (hr0 : 0 < r) (hr : ∀ i j : Fin p, i ≠ j → r < |θ i - θ j|)
    (hδ0 : 0 < δ) (hδ : ∀ i j : Fin p, i ≠ j → δ < |θ i - θ j|) (hν : 0 < ν) {z : ℂ}
    (hz : z ∈ integrandSingularSet θ n \ unboundedBranchCutSet θ n) :
    Cycle.windingNumber z (finiteCutCycleSum θ n δ ν + typeOnePoleCycleSum θ n r) = 1 := by
  have hseg (q) (hq : q ∈ pairAdjacent (oddIndices n)) {w : ℂ}
      (hw : w ∈ ((↑) : ℝ → ℂ) '' Icc (-θ q.2) (-θ q.1)) : w ∈ branchCutSegments θ n := by
    rw [branchCutSegments_def]; exact Or.inl (mem_iUnion₂.mpr ⟨(θ q.1, θ q.2),
      by rw [finiteBranchCutPairs_def]; exact List.mem_map.mpr ⟨q, hq, rfl⟩, hw⟩)
  rw [map_add]
  rcases mem_integrandSingularSet_cases hθ hz.1 with ⟨q, hq, x, hx, rfl⟩ | hunb | ⟨j, hj, rfl⟩
  · have hfin : Cycle.windingNumber (x : ℂ) (finiteCutCycleSum θ n δ ν) = 1 := by
      rw [finiteCutCycleSum_def, map_list_sum, finiteCutCycles_def, List.map_map,
        finiteBranchCutPairs_def, List.map_map]
      refine list_sum_eq_one_of_unique _ (pairAdjacent_nodup (pairwise_oddIndices n)) hq
        (windingNumber_rectCycle_eq_one (mem_Ioo_rect_coords.mpr
          ⟨⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩,
           ⟨by simp; linarith, by simp; linarith⟩⟩))
        fun q' hq' hne ↦ windingNumber_rectCycle_eq_zero (notMem_finiteCutRect_of_ne hθ hδ0 hδ hq'
          hz.1 fun ⟨y, hy1, hyx⟩ ↦ by
            have := Complex.ofReal_inj.mp hyx; subst this
            rcases pairAdjacent_lt_or_gt_mem (pairwise_oddIndices n) hq hq' hne.symm with
              hl | hl <;> have := hθ hl <;> linarith [hx.1, hx.2, hy1.1, hy1.2])
    rw [hfin, windingNumber_typeOnePoleSum_eq_zero hθ hr0 hr hz.1
      fun k hk hzk ↦ (isTypeOneEven_sep hθ hk).2.2 (hzk ▸ hseg q hq ⟨x, hx, rfl⟩), add_zero]
  · exact (hz.2 hunb).elim
  · have hpol : Cycle.windingNumber (-(θ j : ℂ)) (typeOnePoleCycleSum θ n r) = 1 := by
      rw [typeOnePoleCycleSum_def, map_list_sum, typeOnePoleCycles_def, List.map_map]
      have hnd : (typeOnePoles θ n).Nodup := by
        rw [typeOnePoles_def, evenIndices_def]
        exact (((List.nodup_finRange p).filter _).filter _).map hθ.injective
      refine list_sum_eq_one_of_unique _ hnd (mem_typeOnePoles_iff.mpr ⟨j, hj, rfl⟩)
        (Cycle.windingNumber_circleCycle_eq_one_of_dist_lt (by simpa using hr0)) fun c hc hne ↦ ?_
      rcases mem_typeOnePoles_iff.mp hc with ⟨k, hk, rfl⟩
      exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hr0.le
        (dist_of_typeOnePole_ge hθ hr hk hz.1 fun hjk ↦
          hne (by simpa [Complex.ofReal_inj] using hjk.symm))
    rw [windingNumber_finiteCutSum_eq_zero (ν := ν) hθ hδ0 hδ hz.1
      fun q hq hmem ↦ (isTypeOneEven_sep hθ hj).2.2 (hseg q hq hmem), hpol, zero_add]

/-- Winding number `0` of `finiteCutCycleSum + typeOnePoleCycleSum` on `unboundedBranchCutSet`. -/
theorem windingNumber_sum_cycles_eq_zero {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (n : Fin p → ℕ) {r δ ν : ℝ} (hr0 : 0 < r) (hr : ∀ i j : Fin p, i ≠ j → r < |θ i - θ j|)
    (hδ0 : 0 < δ) (hδ : ∀ i j : Fin p, i ≠ j → δ < |θ i - θ j|) {z : ℂ}
    (hz : z ∈ unboundedBranchCutSet θ n) :
    Cycle.windingNumber z (finiteCutCycleSum θ n δ ν + typeOnePoleCycleSum θ n r) = 0 := by
  have hz_sing : z ∈ integrandSingularSet θ n := by
    rw [integrandSingularSet_def, branchCutSegments_def]
    exact Or.inl (Or.inr ((unboundedBranchCutSet_def θ n) ▸ hz))
  rw [map_add, windingNumber_finiteCutSum_eq_zero hθ hδ0 hδ hz_sing fun q hq hmem ↦ by
      rcases mem_unboundedBranchCutSet_iff.mp hz with ⟨k, hk, _, _, rfl⟩
      rcases hmem with ⟨y, hy, hyx⟩; have := Complex.ofReal_inj.mp hyx
      have := hθ (pairAdjacent_lt_oddTail (pairwise_oddIndices n) hk hq); linarith [hy.1],
    windingNumber_typeOnePoleSum_eq_zero hθ hr0 hr hz_sing fun j hj hzj ↦
      (isTypeOneEven_sep hθ hj).2.2 (by
        rw [← hzj, branchCutSegments_def]; exact Or.inr ((unboundedBranchCutSet_def θ n) ▸ hz)),
    add_zero]

/-- Existence of small separation radii `r` and `δ` (`2 * δ < |θ i - θ j|`) isolating all poles
`-(θ i)` and branch cuts. -/
theorem exists_pole_cut_radii {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    (hpos : ∀ i : Fin p, 0 < θ i) :
    ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ (∀ i j : Fin p, i ≠ j → r < |θ i - θ j|) ∧
      (∀ i j : Fin p, i ≠ j → 2 * δ < |θ i - θ j|) ∧
      (∀ i : Fin p, r < θ i) ∧ (∀ i : Fin p, δ < θ i) := by
  let S : Finset ℝ := insert 1 ((Finset.univ.image θ) ∪ ((Finset.univ.filter
    fun q : Fin p × Fin p ↦ q.1 ≠ q.2).image fun q ↦ |θ q.1 - θ q.2|))
  let g : ℝ := S.inf' (Finset.insert_nonempty _ _) id
  have hg : 0 < g := (Finset.lt_inf'_iff _).mpr fun x hx ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨i, rfl⟩ | ⟨q, hq, rfl⟩
    · exact one_pos
    · exact hpos i
    · exact abs_pos.mpr (sub_ne_zero.mpr (hθ.injective.ne hq))
  have hθ_ge (i : Fin p) : g ≤ θ i := Finset.inf'_le id (by simp [S])
  have hgap (i j : Fin p) (hij : i ≠ j) : g ≤ |θ i - θ j| := by
    refine Finset.inf'_le id ?_
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    right; right; exact ⟨(i, j), hij, rfl⟩
  exact ⟨g / 3, g / 3, by positivity, by positivity, fun i j h ↦ by linarith [hgap i j h],
    fun i j h ↦ by linarith [hgap i j h], fun i ↦ by linarith [hθ_ge i],
    fun i ↦ by linarith [hθ_ge i]⟩

/-- Three-rectangle contour `R_top + R_bot + R_mid` isolating `(-∞, -c]` to the left of
`x_split > -c` (`BranchCutTheorems.lean` Theorem 1, odd count of odds). -/
def threeRectCycle (M x_split t₀ ν R : ℝ) : Cycle :=
  rectCycle (((-M : ℝ) : ℂ) + (ν : ℂ) * Complex.I) ((t₀ : ℂ) + (R : ℂ) * Complex.I) +
    rectCycle (((-M : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)
      ((t₀ : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I) +
    rectCycle ((x_split : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I) ((t₀ : ℂ) + (ν : ℂ) * Complex.I)
/-- Unfolding lemma for `threeRectCycle`. -/
theorem threeRectCycle_def (M x_split t₀ ν R : ℝ) :
    threeRectCycle M x_split t₀ ν R =
      rectCycle (((-M : ℝ) : ℂ) + (ν : ℂ) * Complex.I) ((t₀ : ℂ) + (R : ℂ) * Complex.I) +
        rectCycle (((-M : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)
          ((t₀ : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I) +
        rectCycle ((x_split : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I)
          ((t₀ : ℂ) + (ν : ℂ) * Complex.I) := by rw [threeRectCycle]

/-- Coordinate bounds for any bounded singular point `z ∈ integrandSingularSet \ unbounded`. -/
theorem integrandSingularSet_bounded_coords {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {n : Fin p → ℕ} {c x_split t₀ : ℝ} (hc : unboundedBranchCutStart θ n = some c)
    (hx_hi : ∀ i : Fin p, θ i < c → x_split < -(θ i)) (ht₀ : ∀ i : Fin p, -(θ i) < t₀)
    {z : ℂ} (hz : z ∈ integrandSingularSet θ n \ unboundedBranchCutSet θ n) :
    x_split < z.re ∧ z.re < t₀ ∧ z.im = 0 := by
  have hc' := hc; rw [unboundedBranchCutStart_def, Option.map_eq_some_iff] at hc'
  rcases hc' with ⟨k, hk, rfl⟩
  rcases mem_integrandSingularSet_cases hθ hz.1 with ⟨q, hq, x, hx, rfl⟩ | hunb | ⟨j, hj, rfl⟩
  · have hlt := hθ (pairAdjacent_lt_oddTail (pairwise_oddIndices n) hk hq)
    simpa using ⟨by linarith [hx.1, hx_hi q.2 hlt], by linarith [hx.2, ht₀ q.1]⟩
  · exact (hz.2 hunb).elim
  · have hlt := hθ ((isTypeOneEven_sep hθ hj).2.1 k hk)
    simpa using ⟨hx_hi j hlt, ht₀ j⟩

private lemma isIn_rect_of_im_ne {p : ℕ} {θ : Fin p → ℝ} {n : Fin p → ℕ} {x₁ x₂ y₁ y₂ : ℝ}
    (hy : y₁ ≤ y₂) (h0 : 0 < y₁ ∨ y₂ < 0) : Cycle.IsIn (rectCycle ((x₁ : ℂ) + (y₁ : ℂ) *
      Complex.I) ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I)) ((integrandSingularSet θ n)ᶜ) :=
  isIn_rectCycle_iff.mpr fun _ hz hzs ↦ notMem_integrandSingularSet_of_im_ne_zero (by
    have hr := (mem_rect_coords.mp ((Complex.isClosed_rectangle _ _).frontier_subset hz)).2
    rw [uIcc_of_le hy] at hr; rcases h0 with h | h <;> linarith [hr.1, hr.2]) hzs
private lemma windingNumber_rect_eq_zero_of_im {x₁ x₂ y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) {z : ℂ}
    (hz : z.im < y₁ ∨ y₂ < z.im) : Cycle.windingNumber z
      (rectCycle ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I)) = 0 :=
  windingNumber_rectCycle_eq_zero fun hr ↦ by
    rw [mem_rect_coords, uIcc_of_le hy] at hr; rcases hz with h | h <;> linarith [hr.2.1, hr.2.2]

/-- Containment of `threeRectCycle` inside `(integrandSingularSet θ n)ᶜ`. -/
theorem isIn_threeRectCycle {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ) (n : Fin p → ℕ)
    {c M x_split t₀ ν R : ℝ} (hc : unboundedBranchCutStart θ n = some c)
    (hx_lo : -c < x_split) (hx_hi : ∀ i : Fin p, θ i < c → x_split < -(θ i))
    (ht₀ : ∀ i : Fin p, -(θ i) < t₀) (hν : 0 < ν) (hνR : ν ≤ R) :
    Cycle.IsIn (threeRectCycle M x_split t₀ ν R) ((integrandSingularSet θ n)ᶜ) := by
  rw [threeRectCycle_def]
  refine ((isIn_rect_of_im_ne hνR (Or.inl hν)).add
    (isIn_rect_of_im_ne (by linarith : -R ≤ -ν) (Or.inr (by linarith)))).add
    (isIn_rectCycle_iff.mpr fun z hz hzs ↦ ?_)
  by_cases him0 : z.im = 0
  · rw [mem_frontier_rect_coords] at hz; rcases hz with ⟨_, him_eq⟩ | ⟨hre_eq, _⟩
    · rcases him_eq with h1 | h1 <;> linarith
    · by_cases hunb : z ∈ unboundedBranchCutSet θ n
      · rcases mem_unboundedBranchCutSet_iff.mp hunb with ⟨k, hk, _, _, rfl⟩
        have hck : θ k = c :=
          Option.some.inj (by simpa [unboundedBranchCutStart_def, hk] using hc)
        have htk : -c < t₀ := hck ▸ ht₀ k
        rcases hre_eq with h1 | h1 <;> simp only [Complex.ofReal_re] at h1 <;> linarith
      · have hb := integrandSingularSet_bounded_coords hθ hc hx_hi ht₀ ⟨hzs, hunb⟩
        rcases hre_eq with h1 | h1 <;> linarith [hb.1, hb.2.1]
  · exact notMem_integrandSingularSet_of_im_ne_zero him0 hzs

/-- Null-homology of `threeRectCycle` in `{t : ℂ | t.re < B}`. -/
theorem isNullHomologous_threeRectCycle_of_re_lt {M x_split t₀ ν R B : ℝ}
    (hMt : -M ≤ t₀) (hxt : x_split ≤ t₀) (htB : t₀ < B) :
    Cycle.IsNullHomologous (threeRectCycle M x_split t₀ ν R) {t : ℂ | t.re < B} := by
  rw [threeRectCycle_def]
  refine ((isNullHomologous_rectCycle fun z hz ↦ ?_).add
    (isNullHomologous_rectCycle fun z hz ↦ ?_)).add (isNullHomologous_rectCycle fun z hz ↦ ?_) <;>
    [rw [mem_rect_coords, uIcc_of_le hMt] at hz;
     rw [mem_rect_coords, uIcc_of_le hMt] at hz;
     rw [mem_rect_coords, uIcc_of_le hxt] at hz] <;> exact hz.1.2.trans_lt htB

/-- Null-homology of `threeRectCycle` in `Set.univ`. -/
theorem isNullHomologous_threeRectCycle_univ (M x_split t₀ ν R : ℝ) :
    Cycle.IsNullHomologous (threeRectCycle M x_split t₀ ν R) univ := Cycle.isNullHomologous_univ _

/-- Winding number `0` of `threeRectCycle` on `unboundedBranchCutSet θ n`. -/
theorem windingNumber_threeRectCycle_eq_zero {p : ℕ} {θ : Fin p → ℝ} {n : Fin p → ℕ}
    {c M x_split t₀ ν R : ℝ} (hc : unboundedBranchCutStart θ n = some c)
    (hx_lo : -c < x_split) (hxt : x_split ≤ t₀) (hν : 0 < ν) (hνR : ν ≤ R) {z : ℂ}
    (hz : z ∈ unboundedBranchCutSet θ n) :
    Cycle.windingNumber z (threeRectCycle M x_split t₀ ν R) = 0 := by
  rw [unboundedBranchCutSet_def, hc, Option.elim_some] at hz; rcases hz with ⟨x, hx, rfl⟩
  rw [threeRectCycle_def, map_add, map_add,
    windingNumber_rect_eq_zero_of_im hνR (Or.inl (by simp [hν])),
    windingNumber_rect_eq_zero_of_im (by linarith : -R ≤ -ν) (Or.inr (by simp [hν])),
    windingNumber_rectCycle_eq_zero fun hr ↦ by
      rw [mem_rect_coords, uIcc_of_le hxt] at hr; simp only [Complex.ofReal_re] at hr
      linarith [mem_Iic.mp hx, hr.1.1], add_zero, add_zero]

/-- Winding number `1` of `threeRectCycle` on every bounded singular point
`z ∈ integrandSingularSet θ n \ unboundedBranchCutSet θ n`. -/
theorem windingNumber_threeRectCycle_eq_one {p : ℕ} {θ : Fin p → ℝ} (hθ : StrictMono θ)
    {n : Fin p → ℕ} {c M x_split t₀ ν R : ℝ} (hc : unboundedBranchCutStart θ n = some c)
    (hx_hi : ∀ i : Fin p, θ i < c → x_split < -(θ i)) (ht₀ : ∀ i : Fin p, -(θ i) < t₀)
    (hν : 0 < ν) (hνR : ν ≤ R) {z : ℂ}
    (hz : z ∈ integrandSingularSet θ n \ unboundedBranchCutSet θ n) :
    Cycle.windingNumber z (threeRectCycle M x_split t₀ ν R) = 1 := by
  have hz_b := integrandSingularSet_bounded_coords hθ hc hx_hi ht₀ hz
  rw [threeRectCycle_def, map_add, map_add,
    windingNumber_rect_eq_zero_of_im hνR (Or.inl (by linarith [hz_b.2.2])),
    windingNumber_rect_eq_zero_of_im (by linarith : -R ≤ -ν) (Or.inr (by linarith [hz_b.2.2])),
    windingNumber_rectCycle_eq_one (mem_Ioo_rect_coords.mpr
      ⟨⟨hz_b.1, hz_b.2.1⟩, ⟨by linarith [hz_b.2.2], by linarith [hz_b.2.2]⟩⟩),
    zero_add, zero_add]

/-- Edge-cancellation expansion of `Cycle.integral f (threeRectCycle M x_split t₀ ν R)`. -/
theorem integral_threeRectCycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M x_split t₀ ν R : ℝ} {f : ℂ → E}
    (hf : ContinuousOn f
      (frontier (Complex.Rectangle (((-M : ℝ) : ℂ) + (ν : ℂ) * Complex.I)
          ((t₀ : ℂ) + (R : ℂ) * Complex.I)) ∪
        frontier (Complex.Rectangle (((-M : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)
          ((t₀ : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I)) ∪
        frontier (Complex.Rectangle ((x_split : ℂ) + ((-ν : ℝ) : ℂ) * Complex.I)
          ((t₀ : ℂ) + (ν : ℂ) * Complex.I))))
    (hMx : -M ≤ x_split) (hxt : x_split ≤ t₀) (hν : 0 ≤ ν) (hνR : ν ≤ R) :
    Cycle.integral f (threeRectCycle M x_split t₀ ν R) =
      Complex.I • (∫ y : ℝ in (-R)..R, f ((t₀ : ℂ) + y * Complex.I)) +
        (∫ x : ℝ in (-M)..t₀, f ((x : ℂ) - (R : ℂ) * Complex.I)) -
        (∫ x : ℝ in (-M)..t₀, f ((x : ℂ) + (R : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in ν..R, f ((-M : ℂ) + y * Complex.I)) -
        Complex.I • (∫ y : ℝ in (-R)..(-ν), f ((-M : ℂ) + y * Complex.I)) +
        (∫ x : ℝ in (-M)..x_split, f ((x : ℂ) + (ν : ℂ) * Complex.I)) -
        (∫ x : ℝ in (-M)..x_split, f ((x : ℂ) - (ν : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (-ν)..ν, f ((x_split : ℂ) + y * Complex.I)) := by
  have htop := hf.mono (subset_union_left.trans subset_union_left)
  have hbot := hf.mono (subset_union_right.trans subset_union_left)
  have hmid := hf.mono subset_union_right; have hMt : -M ≤ t₀ := hMx.trans hxt
  have hint_h {x₁ x₂ y₁ y₂ y a b : ℝ} (hx : x₁ ≤ x₂) (hfR : ContinuousOn f (frontier
      (Complex.Rectangle ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I))))
      (hy : y = y₁ ∨ y = y₂) (hab : a ≤ b) (ha : x₁ ≤ a) (hb : b ≤ x₂) :
      IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * Complex.I)) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hfR.comp (by fun_prop) fun x hxI ↦ by
      rw [mem_frontier_rect_coords, uIcc_of_le hx]
      exact Or.inl ⟨⟨by simpa using ha.trans hxI.1, by simpa using hxI.2.trans hb⟩,
        by simpa using hy⟩)
  have hint_v {x₁ x₂ y₁ y₂ : ℝ} (hy : y₁ ≤ y₂) (hfR : ContinuousOn f (frontier
      (Complex.Rectangle ((x₁ : ℂ) + (y₁ : ℂ) * Complex.I) ((x₂ : ℂ) + (y₂ : ℂ) * Complex.I)))) :
      IntervalIntegrable (fun y : ℝ ↦ f ((x₂ : ℂ) + (y : ℂ) * Complex.I)) volume y₁ y₂ :=
    ContinuousOn.intervalIntegrable_of_Icc hy (hfR.comp (by fun_prop) fun y hyI ↦ by
      rw [mem_frontier_rect_coords, uIcc_of_le hy]
      exact Or.inr ⟨Or.inr (by simp), by simpa using hyI⟩)
  rw [threeRectCycle_def, map_add, map_add, integral_rectCycle htop, integral_rectCycle hbot,
    integral_rectCycle hmid]
  have hpv_s := (intervalIntegral.integral_add_adjacent_intervals
    (hint_h hMt htop (Or.inl rfl) hMx le_rfl hxt)
    (hint_h hMt htop (Or.inl rfl) hxt hMx le_rfl)).symm
  have hnv_s := (intervalIntegral.integral_add_adjacent_intervals
    (hint_h hMt hbot (Or.inr rfl) hMx le_rfl hxt)
    (hint_h hMt hbot (Or.inr rfl) hxt hMx le_rfl)).symm
  have hr_s : (∫ y : ℝ in (-R)..R, f ((t₀ : ℂ) + y * Complex.I)) =
      (∫ y : ℝ in (-R)..(-ν), f ((t₀ : ℂ) + y * Complex.I)) +
        (∫ y : ℝ in (-ν)..ν, f ((t₀ : ℂ) + y * Complex.I)) +
        ∫ y : ℝ in ν..R, f ((t₀ : ℂ) + y * Complex.I) := by
    have h1 := hint_v (by linarith : -R ≤ -ν) hbot; have h2 := hint_v (by linarith : -ν ≤ ν) hmid
    rw [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    exact (intervalIntegral.integral_add_adjacent_intervals (h1.trans h2)
      (hint_v hνR htop)).symm
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    zero_add] at hpv_s hnv_s hr_s ⊢
  simp_rw [Complex.ofReal_neg, show ∀ (x y : ℝ), (x : ℂ) + -(y : ℂ) * Complex.I =
    (x : ℂ) - (y : ℂ) * Complex.I from fun x y ↦ by ring] at hnv_s ⊢
  rw [hpv_s, hnv_s, hr_s, smul_add, smul_add]; abel

end Cycles

end Papers.arxiv_2305_07434
