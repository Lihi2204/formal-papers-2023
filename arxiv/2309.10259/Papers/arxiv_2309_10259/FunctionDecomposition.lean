

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "Rational deformations of the
   set of multiple zeta-star values", arXiv:2309.10259v1, https://arxiv.org/abs/2309.10259v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10259.JumpFunction
public import Papers.arxiv_2309_10259.OrderStructure

/-!
# Function Decomposition and Main Theorems for Rational Deformations

Formalizes the continuous strictly increasing part $G_n = F_n + H_n$ (Theorem 4.5),
the bounded-variation decomposition $F_n = G_n - H_n$ on $(0, 1]$ (Theorem 1.2), and the
image surjectivity and packaged main theorem (Theorem 1.1).

## Main declarations (`Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation`)

- **Left-continuity of $F_n$**: `continuousWithinAt_deformFn_Iio_of_mem_Ioc`.
- **Continuous strictly increasing part $G_n$ (Theorem 4.5)**: `contDeformFn` (`_def`, `_apply`,
  `_zero`, `one_lt_contDeformFn`, `mapsTo_contDeformFn_Ioi_one`, `deformFn_eq_sub`,
  `tendsto_contDeformFn_nhdsWithin_zero`), `continuousAt_contDeformFn_of_mem_dyadic`,
  `continuousOn_contDeformFn`, `strictMonoOn_contDeformFn`.
- **Decomposition theorem (Theorem 1.2)**: `boundedVariationOn_deformFn`,
  `boundedVariationOn_contDeformFn`, `rationalDeformFn_decomposition`.
- **Main image theorem & packaged Theorem 1.1**: `eta_image_sdiff_dyadicIndexSet`,
  `eta_image_infIndexSet`, `rationalDeform_main_theorem`.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 & Section 3 (`lines 145–152`, `410–561`, `1001–1046`, Theorem 1.1).
- Section 1 & Section 4 (`lines 157–158`, `725–999`, Theorem 4.5, Theorem 1.2).
-/

@[expose] public section

namespace Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Private Helpers -/

private abbrev PosList := {u : List ℕ // u ≠ [] ∧ ∀ c ∈ u, 1 ≤ c}

private lemma posList_mem_of_dyadic {y : ℝ} (hy : y ∈ tau '' dyadicIndexSet) :
    dyadicRepList y ≠ [] ∧ ∀ c ∈ dyadicRepList y, 1 ≤ c := by
  have h := dyadicRepList_spec hy; exact ⟨h.1, h.2.1⟩

private noncomputable def tauDyadicEquiv : PosList ≃ (tau '' dyadicIndexSet) where
  toFun u := ⟨tau (dyadicFinRep u.1),
    ⟨dyadicFinRep u.1, dyadicFinRep_mem_dyadicIndexSet u.2.1 u.2.2, rfl⟩⟩
  invFun y := ⟨dyadicRepList y.1, (posList_mem_of_dyadic y.2).1, (posList_mem_of_dyadic y.2).2⟩
  left_inv u := Subtype.ext (dyadicRepList_tau_dyadicFinRep u.2.1 u.2.2)
  right_inv y := Subtype.ext (dyadicRepList_spec y.2).2.2

private def listToOption (l : List ℕ) (hl : ∀ c ∈ l, 1 ≤ c) : Option PosList :=
  if h : l = [] then none else some ⟨l, h, hl⟩

private lemma listToOption_sum {l : List ℕ} (hl : ∀ c ∈ l, 1 ≤ c) :
    Option.elim (listToOption l hl) 0 (fun v ↦ v.1.sum) = l.sum := by
  dsimp only [listToOption]; split_ifs with h <;> simp [h]

private lemma listToOption_eq_imp {l₁ l₂ : List ℕ} (hl₁ : ∀ c ∈ l₁, 1 ≤ c)
    (hl₂ : ∀ c ∈ l₂, 1 ≤ c) (heq : listToOption l₁ hl₁ = listToOption l₂ hl₂) : l₁ = l₂ := by
  dsimp only [listToOption] at heq; split_ifs at heq with h₁ h₂ <;> simp_all

private lemma integrableOn_box_of_continuous {N : ℕ} {φ : (Fin N → ℝ) → ℝ}
    (hφ : Continuous φ) : IntegrableOn φ (box N) volume :=
  hφ.continuousOn.integrableOn_compact (isCompact_box N)

private lemma subProd_cast {M N : ℕ} (h : M = N) (x : Fin N → ℝ) (m : ℕ) :
    subProd (fun i ↦ x (Fin.cast h i)) m = subProd x m := by subst h; rfl

private lemma summable_prod_mul_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun z : α × β ↦ f z.1 * g z.2) := by
  rw [summable_prod_of_nonneg (fun z ↦ mul_nonneg (hf0 z.1) (hg0 z.2))]
  exact ⟨fun a ↦ hg.mul_left (f a), by simpa [hg.tsum_mul_left] using hf.mul_right (∑' b, g b)⟩

private lemma finPosSeq_summable_and_tsum {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1 / 2) (r : ℕ) :
    Summable (fun p : Fin r → ℕ ↦ q ^ (∑ i : Fin r, (p i + 1))) ∧
      (∑' p : Fin r → ℕ, q ^ (∑ i : Fin r, (p i + 1))) = (q / (1 - q)) ^ r := by
  have hq_lt1 : q < 1 := by linarith
  have hgeom : Summable (fun k : ℕ ↦ q ^ (k + 1)) :=
    (summable_geometric_of_lt_one hq₀ hq_lt1).comp_injective Nat.succ_injective
  have hgeom_tsum : (∑' k : ℕ, q ^ (k + 1)) = q / (1 - q) := by
    simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq_lt1, div_eq_mul_inv]
  induction r with
  | zero => exact ⟨(hasSum_fintype _).summable, by rw [tsum_fintype]; simp⟩
  | succ r ih =>
    let e : (Fin (r + 1) → ℕ) ≃ ℕ × (Fin r → ℕ) :=
      { toFun := fun p ↦ (p 0, Fin.tail p), invFun := fun z ↦ Fin.cons z.1 z.2
        left_inv := Fin.cons_self_tail, right_inv := fun z ↦ Prod.ext rfl (by ext i; simp) }
    have hsplit : ∀ z : ℕ × (Fin r → ℕ), q ^ (∑ i : Fin (r + 1), (e.symm z i + 1)) =
        q ^ (z.1 + 1) * q ^ (∑ i : Fin r, (z.2 i + 1)) := fun z ↦ by
      change q ^ (∑ i : Fin (r + 1), (Fin.cons z.1 z.2 i + 1)) = _
      rw [Fin.sum_univ_succ]; simp [pow_add]
    have hprod_sum :=
      summable_prod_mul_of_nonneg hgeom ih.1 (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine ⟨e.symm.summable_iff.mp (hprod_sum.congr fun z ↦ (hsplit z).symm), ?_⟩
    rw [← e.symm.tsum_eq, tsum_congr hsplit, ← hgeom.tsum_mul_tsum ih.1 hprod_sum,
      hgeom_tsum, ih.2, pow_succ']

private def dyadicSigmaEquiv : (Σ r : ℕ, Fin (r + 1) → ℕ) ≃ PosList where
  toFun p := ⟨List.ofFn fun i : Fin (p.1 + 1) ↦ p.2 i + 1,
    fun h ↦ by have := congrArg List.length h; simp at this,
    fun _ hc ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc; omega⟩
  invFun u := ⟨u.1.length - 1, fun i ↦ u.1[i.1]'(by
    have hpos := List.length_pos_of_ne_nil u.2.1; omega) - 1⟩
  left_inv p := by
    have hlen : (List.ofFn fun j : Fin (p.1 + 1) ↦ p.2 j + 1).length - 1 + 1 = p.1 + 1 := by simp
    refine Sigma.ext (by simp) ?_; rw [Fin.heq_fun_iff hlen]; intro i
    have hi : i.1 < p.1 + 1 := by have := i.isLt; simp_all
    change (List.ofFn fun j : Fin (p.1 + 1) ↦ p.2 j + 1)[i.1]'(by simpa using hi) - 1 =
      p.2 (Fin.cast hlen i)
    rw [List.getElem_ofFn]; change p.2 ⟨i.1, hi⟩ + 1 - 1 = p.2 ⟨i.1, hi⟩; omega
  right_inv u := Subtype.ext (by
    have hpos := List.length_pos_of_ne_nil u.2.1
    refine List.ext_getElem (by simp; omega) fun i _ hi₂ ↦ ?_
    rw [List.getElem_ofFn]; exact Nat.sub_add_cancel (u.2.2 u.1[i] (List.getElem_mem hi₂)))

private lemma dyadicList_tail_sum {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1 / 2) (R : ℕ) :
    Summable (fun u : PosList ↦ q ^ u.1.sum) ∧
      (∑' u : PosList, if R < u.1.length then q ^ u.1.sum else 0) =
        (q / (1 - q)) ^ R * (q / (1 - 2 * q)) := by
  let s : ℝ := q / (1 - q); have h1q_pos : 0 < 1 - q := by linarith
  have hs_geom : Summable (fun r : ℕ ↦ s ^ (r + 1)) :=
    (summable_geometric_of_lt_one (div_nonneg hq₀ h1q_pos.le)
      ((div_lt_one h1q_pos).mpr (by linarith))).comp_injective Nat.succ_injective
  have hs_tsum : (∑' r : ℕ, s ^ (r + 1)) = q / (1 - 2 * q) := by
    simp_rw [pow_succ']; rw [tsum_mul_left, tsum_geometric_of_lt_one (div_nonneg hq₀ h1q_pos.le)
      ((div_lt_one h1q_pos).mpr (by linarith))]
    dsimp only [s]; field_simp [h1q_pos.ne', (by linarith : 1 - 2 * q ≠ 0)]; ring
  have hsig_sum : Summable (fun p : Σ r : ℕ, Fin (r + 1) → ℕ ↦
      q ^ (∑ i : Fin (p.1 + 1), (p.2 i + 1))) :=
    (summable_sigma_of_nonneg (fun _ ↦ by positivity)).2
      ⟨fun r ↦ (finPosSeq_summable_and_tsum hq₀ hq₁ (r + 1)).1, by
        simpa [s, fun r ↦ (finPosSeq_summable_and_tsum hq₀ hq₁ (r + 1)).2] using hs_geom⟩
  refine ⟨dyadicSigmaEquiv.summable_iff.mp (hsig_sum.congr fun p ↦ by
    change q ^ (∑ i : Fin (p.1 + 1), (p.2 i + 1)) = q ^ (List.ofFn _).sum; rw [List.sum_ofFn]), ?_⟩
  let f : (Σ r : ℕ, Fin (r + 1) → ℕ) → ℝ := fun p ↦
    if R ≤ p.1 then q ^ (∑ i : Fin (p.1 + 1), (p.2 i + 1)) else 0
  have hf_r : ∀ r, Summable (fun p : Fin (r + 1) → ℕ ↦ f ⟨r, p⟩) := fun r ↦ by
    by_cases hr : R ≤ r
    · simpa [f, hr] using (finPosSeq_summable_and_tsum hq₀ hq₁ (r + 1)).1
    · simp [f, hr, summable_zero]
  have hf_sum : Summable f := (summable_sigma_of_nonneg fun p ↦ by
    dsimp [f]; split_ifs <;> positivity).2 ⟨hf_r, Summable.of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun r ↦ by
        by_cases hr : R ≤ r
        · simp [f, hr, (finPosSeq_summable_and_tsum hq₀ hq₁ (r + 1)).2, s]
        · simp only [f, hr, ↓reduceIte, tsum_zero]; positivity) hs_geom⟩
  have h0 : Summable (fun r : ℕ ↦ if R ≤ r then s ^ (r + 1) else 0) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun r ↦ by split_ifs <;> [exact le_rfl; positivity]) hs_geom
  rw [← Equiv.tsum_eq dyadicSigmaEquiv (fun u ↦ if R < u.1.length then q ^ u.1.sum else 0),
    tsum_congr (fun p ↦ show (if R < (dyadicSigmaEquiv p).1.length then
        q ^ (dyadicSigmaEquiv p).1.sum else 0) = f p by
      have hlen : (dyadicSigmaEquiv p).1.length = p.1 + 1 := by
        change (List.ofFn fun i : Fin (p.1 + 1) ↦ p.2 i + 1).length = p.1 + 1; simp
      have hsum_p : (dyadicSigmaEquiv p).1.sum = ∑ i : Fin (p.1 + 1), (p.2 i + 1) := by
        change (List.ofFn fun i : Fin (p.1 + 1) ↦ p.2 i + 1).sum = _; rw [List.sum_ofFn]
      simp only [hlen, hsum_p, show R < p.1 + 1 ↔ R ≤ p.1 by omega, f]),
    hf_sum.tsum_sigma' hf_r, show (fun r : ℕ ↦ ∑' p : Fin (r + 1) → ℕ, f ⟨r, p⟩) =
      fun r : ℕ ↦ if R ≤ r then s ^ (r + 1) else 0 from funext fun r ↦ by
        by_cases hr : R ≤ r <;> simp [f, hr, (finPosSeq_summable_and_tsum hq₀ hq₁ (r + 1)).2, s],
    ← h0.sum_add_tsum_nat_add R, Finset.sum_eq_zero fun r hr ↦
      ite_eq_right (Nat.not_le_of_lt (Finset.mem_range.mp hr)), zero_add,
    show (∑' k : ℕ, if R ≤ k + R then s ^ (k + R + 1) else 0) = s ^ R * ∑' k : ℕ, s ^ (k + 1) by
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by
        rw [ite_eq_left (Nat.le_add_left R k), show k + R + 1 = R + (k + 1) by omega, pow_add],
    hs_tsum]

private lemma dyadicList_pow_sum_summable_and_tsum {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1 / 2) :
    Summable (fun u : PosList ↦ q ^ u.1.sum) ∧ (∑' u : PosList, q ^ u.1.sum) = q / (1 - 2 * q) :=
  have h := dyadicList_tail_sum hq₀ hq₁ 0
  ⟨h.1, by rw [tsum_congr fun u ↦ (ite_eq_left (List.length_pos_of_ne_nil u.2.1)).symm,
    h.2, pow_zero, one_mul]⟩

private lemma prod_nat_option_dyadic_summable_and_tsum {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1 / 2) :
    Summable (fun z : ℕ × Option PosList ↦ q ^ (z.1 + Option.elim z.2 0 (fun v ↦ v.1.sum))) ∧
      (∑' z : ℕ × Option PosList, q ^ (z.1 + Option.elim z.2 0 (fun v ↦ v.1.sum))) =
        1 / (1 - 2 * q) := by
  have hq_lt1 : q < 1 := by linarith
  have hgeom : Summable (fun a : ℕ ↦ q ^ a) := summable_geometric_of_lt_one hq₀ hq_lt1
  let f : Option PosList → ℝ := fun o ↦ q ^ Option.elim o 0 (fun v ↦ v.1.sum)
  let e : PosList ⊕ PUnit.{1} ≃ Option PosList := (Equiv.optionEquivSumPUnit PosList).symm
  have h1 : Summable ((f ∘ e) ∘ Sum.inl) := (dyadicList_pow_sum_summable_and_tsum hq₀ hq₁).1
  have h2 : Summable ((f ∘ e) ∘ Sum.inr) := (hasSum_fintype _).summable
  have hopt_sum : Summable f := e.summable_iff.mp (Summable.sum (f ∘ e) h1 h2)
  have hopt_t : (∑' o, f o) = (1 - q) / (1 - 2 * q) := by
    rw [← e.tsum_eq]; change (∑' x, (f ∘ e) x) = _
    rw [h1.tsum_sum h2, show (∑' x : PUnit.{1}, (f ∘ e) (Sum.inr x)) = 1 by
      rw [tsum_fintype]; simp [f, e]]
    change (∑' v, f (some v)) + 1 = _
    rw [show (fun v : PosList ↦ f (some v)) = fun v ↦ q ^ v.1.sum from rfl,
      (dyadicList_pow_sum_summable_and_tsum hq₀ hq₁).2, div_add_one (by linarith)]; ring
  have hprod_mul :=
    summable_prod_mul_of_nonneg hgeom hopt_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hsplit : (fun z : ℕ × Option PosList ↦ q ^ (z.1 + Option.elim z.2 0 (fun v ↦ v.1.sum))) =
      fun z ↦ q ^ z.1 * f z.2 := funext fun z ↦ pow_add _ _ _
  refine ⟨hsplit ▸ hprod_mul, ?_⟩
  rw [hsplit, ← hgeom.tsum_mul_tsum hopt_sum hprod_mul, tsum_geometric_of_lt_one hq₀ hq_lt1, hopt_t,
    one_div, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (by linarith : 1 - q ≠ 0), one_mul]

private lemma q_inv_lt_half {n : ℕ} (hn : 1 ≤ n) : ((n : ℝ) + 2)⁻¹ < 1 / 2 := by
  rw [one_div, inv_lt_inv₀ (by positivity) two_pos]
  linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]

private lemma rationalDeform_le_of_length_eq_le (n : ℕ) {m v : List ℕ} (hlen : m.length = v.length)
    (hle : ∀ i : Fin m.length, m[i.1] ≤ v[(finCongr hlen i).1]) :
    rationalDeform n v ≤ rationalDeform n m := by
  rw [rationalDeform_eq_sum, rationalDeform_eq_sum]
  let φ : (Fin v.length → ℕ) → (Fin m.length → ℕ) := fun e i ↦ e (finCongr hlen i)
  have hbij : ∑ e ∈ Fintype.piFinset (fun _ : Fin v.length ↦ Finset.range (n + 1)),
      (∏ s : Fin v.length, 1 / (((suffixSumEquiv v.length e).1 s + 1 : ℝ) ^ v[s.1])) ≤
      ∑ e ∈ Fintype.piFinset (fun _ : Fin v.length ↦ Finset.range (n + 1)),
        (∏ i : Fin m.length,
          1 / (((suffixSumEquiv m.length (φ e)).1 i + 1 : ℝ) ^ m[i.1])) := by
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [← (finCongr hlen).prod_comp]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
    have hsuf : (suffixSumEquiv v.length e).1 (finCongr hlen i) =
        (suffixSumEquiv m.length (φ e)).1 i := by
      simp only [suffixSumEquiv_apply, φ]
      refine Finset.sum_bij (fun j _ ↦ (finCongr hlen).symm j)
        (fun j hj ↦ by rw [Finset.mem_Ici, Fin.le_def] at hj ⊢; exact hj)
        (fun _ _ _ _ h ↦ (finCongr hlen).symm.injective h)
        (fun k hk ↦ ⟨finCongr hlen k, by rw [Finset.mem_Ici, Fin.le_def] at hk ⊢; exact hk,
          Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsuf]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀
      (by linarith [Nat.cast_nonneg (α := ℝ) ((suffixSumEquiv m.length (φ e)).1 i)]) (hle i))
  refine hbij.trans_eq ?_
  refine Finset.sum_bij (fun e _ ↦ φ e)
    (fun e he ↦ Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mp he (finCongr hlen i))
    (fun e₁ _ e₂ _ h ↦ by ext j; simpa [φ] using congr_fun h ((finCongr hlen).symm j))
    (fun e' he' ↦ ⟨fun j ↦ e' ((finCongr hlen).symm j),
      Fintype.mem_piFinset.mpr fun j ↦ Fintype.mem_piFinset.mp he' _,
      by ext i; simp [φ]⟩)
    (fun _ _ ↦ rfl)

private lemma tau_antitone_pointwise {k l : ℕ → ℕ} (hk : k ∈ infIndexSet) (hl : l ∈ infIndexSet)
    (hle : ∀ i, k i ≤ l i) : tau l ≤ tau k := by
  by_cases h : k = l
  · rw [h]
  · exact ((tau_lt_tau_iff hk hl).mp (revLexGt_of_le_ne hle h)).le

private lemma tau_dyadicFinRep_lt_append {u : List ℕ} (hu : u ≠ []) (hu1 : ∀ c ∈ u, 1 ≤ c)
    {b : ℕ} (hb : 1 ≤ b) : tau (dyadicFinRep u) < tau (dyadicFinRep (u ++ [b])) := by
  have hu' : ∀ c ∈ u ++ [b], 1 ≤ c := fun c hc ↦ by
    rw [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl <;> [exact hu1 c hc; exact hb]
  refine (tau_lt_tau_iff (dyadicFinRep_mem_infIndexSet hu')
    (dyadicFinRep_mem_infIndexSet hu1)).mp ?_
  have hpos := List.length_pos_of_ne_nil hu
  refine ⟨u.length - 1, fun i hi ↦ ?_, ?_⟩
  · have hi1 : i + 1 < u.length := by omega
    have hi2 : i + 1 < (u ++ [b]).length := by simp; omega
    rw [dyadicFinRep_of_lt_pred hi2, dyadicFinRep_of_lt_pred hi1,
      List.getElem_append_left (by omega)]
  · have hi2 : (u.length - 1) + 1 < (u ++ [b]).length := by simp; omega
    rw [dyadicFinRep_of_lt_pred hi2, dyadicFinRep_last hu, List.getElem_append_left (by omega)]
    exact Nat.lt_succ_self _

/-! ### Section 1: Left-Continuity of $F_n$ and Continuity/Monotonicity of $G_n$ (Theorem 4.5) -/

section ContinuousPart

/-- $F_n$ is left-continuous at every point $x_0 \in (0, 1]$. -/
theorem continuousWithinAt_deformFn_Iio_of_mem_Ioc (n : ℕ) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioc (0 : ℝ) 1) :
    ContinuousWithinAt (deformFn n) (Set.Iio x₀) x₀ := by
  by_cases hdyad : x₀ ∈ tau '' dyadicIndexSet
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact continuousWithinAt_const.congr (fun x _ ↦ deformFn_zero x) (deformFn_zero x₀)
    · obtain ⟨k₀, hk₀, htau⟩ := hdyad
      obtain ⟨u, hu, hu1, rfl⟩ := exists_dyadicFinRep_of_mem_dyadicIndexSet hk₀
      subst htau; rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      let C : ℝ := ((n : ℝ) * (eFn n 1 + Real.exp (n : ℝ))) * Real.exp (2 * (n : ℝ))
      have hC_nn : 0 ≤ C := by have := one_le_eFn_of_nonneg n zero_le_one; dsimp [C]; positivity
      have htend : Tendsto (fun l : ℕ ↦ C * (2 : ℝ)⁻¹ ^ (u.length + l)) atTop (𝓝 0) := by
        simpa [pow_add, mul_assoc] using ((tendsto_const_nhds (x := C * (2 : ℝ)⁻¹ ^ u.length)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)))
      obtain ⟨l, hl_lt⟩ := ((tendsto_order.1 htend).2 ε hε).exists
      obtain ⟨δ, hδ, hstab⟩ := eventually_tauInv_eq_left_dyadic hu hu1 l
      refine ⟨min δ (tau (dyadicFinRep u)), lt_min hδ hx₀.1, fun y hy_lt hy_dist ↦ ?_⟩
      rw [Real.dist_eq] at hy_dist ⊢
      have hlo : tau (dyadicFinRep u) - δ < y := by
        linarith [(abs_lt.mp (hy_dist.trans_le (min_le_left _ _))).1]
      have hy0 : 0 < y := by linarith [(abs_lt.mp (hy_dist.trans_le (min_le_right _ _))).1]
      have hagree := hstab y hlo hy_lt hy0
      let k := dyadicFinRep u; let m := tauInv y
      have hk := dyadicFinRep_mem_infIndexSet hu1; have hm := tauInv_mem_infIndexSet y
      let v : List ℕ := List.ofFn fun i : Fin (u.length + l) ↦ k i
      have hv1 : ∀ c ∈ v, 1 ≤ c := fun c hc ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc; exact hk i.1
      have htail_eq : tailConstSeq v 1 = k := funext fun i ↦ by
        by_cases hi : i < u.length + l
        · rw [tailConstSeq_of_lt (by simpa [v] using hi)]; dsimp only [v]; rw [List.getElem_ofFn]
        · rw [tailConstSeq_of_le (by simpa [v] using Nat.le_of_not_lt hi)]
          dsimp only [k]; rw [dyadicFinRep_of_le (by omega)]
      have hlo_m : rationalDeform n v < eta n m := by
        rw [show v = List.ofFn fun i : Fin (u.length + l) ↦ m i from List.ext_getElem (by simp [v])
          fun i _ _ ↦ by simp only [v, List.getElem_ofFn]; exact (hagree i (by simp_all [v])).symm]
        exact rationalDeform_prefix_lt_eta hn hm (u.length + l)
      have hle_km : ∀ i, k i ≤ m i := fun i ↦ by
        by_cases hi : i < u.length + l
        · exact (hagree i hi).symm.le
        · dsimp only [k]; rw [dyadicFinRep_of_le (by omega)]; exact hm i
      have hhi_m : eta n m ≤ eta n k := by
        rw [← htail_eq]; exact htail_eq ▸ eta_antitone_pointwise n hk hm hle_km
      have hv_sum : u.length + l ≤ v.sum := by
        have hlen_sum : ∀ w : List ℕ, (∀ c ∈ w, 1 ≤ c) → w.length ≤ w.sum := fun w hw ↦ by
          induction w with
          | nil => simp
          | cons a t ih =>
            have ha := hw a List.mem_cons_self
            have ht := ih fun c hc ↦ hw c (List.mem_cons_of_mem a hc)
            simp; omega
        simpa [v] using hlen_sum v hv1
      have hpow : (2 : ℝ)⁻¹ ^ v.sum ≤ (2 : ℝ)⁻¹ ^ (u.length + l) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hv_sum
      have hgap := (eta_tailConstSeq_one_sub_rationalDeform_le n hv1).trans
        (mul_le_mul_of_nonneg_left hpow hC_nn)
      rw [htail_eq] at hgap
      rw [deformFn_def, deformFn_tau n hk, abs_sub_comm]
      change |eta n k - eta n m| < ε
      rw [abs_of_nonneg (sub_nonneg.mpr hhi_m)]; linarith
  · exact (continuousWithinAt_deformFn_of_notMem_dyadic n ⟨hx₀, hdyad⟩).mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hx₀.1)
        fun _ hx ↦ ⟨hx.1, hx.2.le.trans hx₀.2⟩))

/-- The continuous strictly increasing part $G_n(x) = F_n(x) + H_n(x)$ from Theorem 4.5
and Theorem 1.2. -/
noncomputable def contDeformFn (n : ℕ) (x : ℝ) : ℝ := deformFn n x + jumpFn n x

/-- Definitional formula for `contDeformFn`. -/
theorem contDeformFn_def (n : ℕ) (x : ℝ) : contDeformFn n x = deformFn n x + jumpFn n x := rfl

/-- Pointwise evaluation formula for `contDeformFn`. -/
@[simp, grind =]
theorem contDeformFn_apply (n : ℕ) (x : ℝ) : contDeformFn n x = deformFn n x + jumpFn n x := rfl

/-- At truncation parameter $n = 0$, $G_0(x) = 1$. -/
theorem contDeformFn_zero (x : ℝ) : contDeformFn 0 x = 1 := by
  rw [contDeformFn_def, deformFn_zero, jumpFn_zero, add_zero]

/-- For $n \ge 1$ and $x \in \mathbb{R}$, $1 < G_n(x)$. -/
theorem one_lt_contDeformFn {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : 1 < contDeformFn n x := by
  rw [contDeformFn_def]; linarith [(deformFn_mem_Ioc hn x).1, jumpFn_nonneg n x]

/-- `contDeformFn n` maps $(0, 1]$ into $(1, +\infty)$ for $n \ge 1$ (Theorem 1.2). -/
theorem mapsTo_contDeformFn_Ioi_one {n : ℕ} (hn : 1 ≤ n) :
    Set.MapsTo (contDeformFn n) (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
  fun x _ ↦ one_lt_contDeformFn hn x

/-- Decomposition identity $F_n(x) = G_n(x) - H_n(x)$. -/
theorem deformFn_eq_sub (n : ℕ) (x : ℝ) : deformFn n x = contDeformFn n x - jumpFn n x := by
  rw [contDeformFn_def]; ring

/-- Right limit $\lim_{x \to 0^+} G_n(x) = 1$. -/
theorem tendsto_contDeformFn_nhdsWithin_zero (n : ℕ) :
    Tendsto (contDeformFn n) (𝓝[>] 0) (𝓝 1) := by
  change Tendsto (fun x ↦ deformFn n x + jumpFn n x) (𝓝[>] 0) (𝓝 1)
  simpa only [add_zero] using
    (tendsto_deformFn_nhdsWithin_zero n).add (tendsto_jumpFn_nhdsWithin_zero n)

private lemma dyadic_between_tailConstSeq_prefix_props {u : List ℕ} (hu : u ≠ [])
    (hu1 : ∀ c ∈ u, 1 ≤ c) (l : ℕ) {v : PosList}
    (hlo : tau (dyadicFinRep u) < tau (dyadicFinRep v.1))
    (hhi : tau (dyadicFinRep v.1) < tau (tailConstSeq (u ++ [l + 1]) 1)) :
    (∀ i < u.length, v.1[i]! = u[i]!) ∧ u.length < v.1.length ∧ l ≤ v.1[u.length]! := by
  let w := tailConstSeq (u ++ [l + 1]) 1
  have hu' : ∀ c ∈ u ++ [l + 1], 1 ≤ c := fun c hc ↦ by
    rw [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl <;> [exact hu1 c hc; omega]
  have hw_mem : w ∈ infIndexSet := tailConstSeq_mem_infIndexSet hu' le_rfl
  have hk_mem : dyadicFinRep u ∈ infIndexSet := dyadicFinRep_mem_infIndexSet hu1
  let q := dyadicFinRep v.1; have hq := dyadicFinRep_mem_infIndexSet v.2.2
  have hwq : RevLexGt w q := (tau_lt_tau_iff hw_mem hq).mpr hhi
  have hqk : RevLexGt q (dyadicFinRep u) := (tau_lt_tau_iff hq hk_mem).mpr hlo
  have hpos_u := List.length_pos_of_ne_nil hu
  have hagree_pre : ∀ i < u.length - 1, w i = dyadicFinRep u i := fun i hi ↦ by
    dsimp only [w]
    rw [tailConstSeq_of_lt (by simp; omega), List.getElem_append_left (by omega),
      dyadicFinRep_of_lt_pred (by omega)]
  have hq_pre : ∀ i < u.length - 1, q i = u[i]! := fun i hi ↦ by
    rw [getElem!_pos u i (by omega), ← dyadicFinRep_of_lt_pred (by omega : i + 1 < u.length)]
    exact (revLexGt_sandwich hwq hqk (fun j hj ↦ hagree_pre j hj) i hi).trans
      (hagree_pre i hi)
  have hq_last : q (u.length - 1) = u[u.length - 1]! := by
    have hw_last : w (u.length - 1) = u[u.length - 1]! := by
      dsimp only [w]
      rw [tailConstSeq_of_lt (by simp only [List.length_append, List.length_singleton]; omega),
        List.getElem_append_left (by omega), getElem!_pos u (u.length - 1) (by omega)]
    have hk_last : dyadicFinRep u (u.length - 1) = u[u.length - 1]! + 1 := by
      rw [dyadicFinRep_last hu, getElem!_pos u _ (by omega)]
    have hle_wq : w (u.length - 1) ≤ q (u.length - 1) := by
      rcases hwq with ⟨r, hr, hlt⟩
      rcases lt_trichotomy r (u.length - 1) with hr' | rfl | hr'
      · have h1 := hq_pre r hr'
        have h2 : w r = u[r]! := by
          rw [hagree_pre r hr', dyadicFinRep_of_lt_pred (by omega : r + 1 < u.length),
            getElem!_pos u r (by omega)]
        exact absurd (h2.trans h1.symm) hlt.ne
      · exact hlt.le
      · exact (hr _ hr').le
    have hle_qk : q (u.length - 1) ≤ dyadicFinRep u (u.length - 1) := by
      rcases hqk with ⟨r, hr, hlt⟩
      rcases lt_trichotomy r (u.length - 1) with hr' | rfl | hr'
      · have h1 := hq_pre r hr'
        have h2 : dyadicFinRep u r = u[r]! := by
          rw [dyadicFinRep_of_lt_pred (by omega : r + 1 < u.length),
            getElem!_pos u r (by omega)]
        exact absurd (h1.trans h2.symm) hlt.ne
      · exact hlt.le
      · exact (hr _ hr').le
    by_contra hne
    have hq_eq_k : q (u.length - 1) = dyadicFinRep u (u.length - 1) := by omega
    have hle_all : ∀ i, dyadicFinRep u i ≤ q i := fun i ↦ by
      rcases lt_trichotomy i (u.length - 1) with hi | rfl | hi
      · rw [hq_pre i hi, dyadicFinRep_of_lt_pred (by omega), getElem!_pos u i (by omega)]
      · rw [hq_eq_k]
      · rw [dyadicFinRep_of_le (by omega)]; exact hq i
    exact revLexGt_asymm hqk (revLexGt_of_le_ne hle_all (fun heq ↦ hlo.ne (congrArg tau heq)))
  have hlen_gt : u.length < v.1.length := by
    by_contra hle_len
    have hle' : v.1.length ≤ u.length := Nat.le_of_not_lt hle_len
    have hagree_u : ∀ i < u.length, q i = w i := fun i hi ↦ by
      rcases lt_or_eq_of_le (Nat.le_pred_of_lt hi) with hi' | rfl
      · have hi'' : i < u.length - 1 := hi'
        rw [hq_pre i hi'']; dsimp only [w]
        rw [tailConstSeq_of_lt (by simp only [List.length_append, List.length_singleton]; omega),
          List.getElem_append_left (by omega), getElem!_pos u i (by omega)]
      · change q (u.length - 1) = w (u.length - 1)
        rw [hq_last]; dsimp only [w]
        rw [tailConstSeq_of_lt (by simp only [List.length_append, List.length_singleton]; omega),
          List.getElem_append_left (by omega), getElem!_pos u _ (by omega)]
    rcases Nat.eq_zero_or_pos l with rfl | hl_pos
    · have hqw : q = w := funext fun i ↦ by
        rcases lt_trichotomy i u.length with hi | rfl | hi
        · exact hagree_u i hi
        · dsimp only [q, w]
          rw [dyadicFinRep_of_le hle', tailConstSeq_of_lt (by simp),
            List.getElem_append_right (by simp)]
          simp
        · dsimp only [q, w]
          rw [dyadicFinRep_of_le (by omega),
            tailConstSeq_of_le (by simp only [List.length_append, List.length_singleton]; omega)]
      exact hhi.ne (congrArg tau hqw)
    · have hq_lt_w : q u.length < w u.length := by
        dsimp only [q, w]
        rw [dyadicFinRep_of_le hle', tailConstSeq_of_lt (by simp),
          List.getElem_append_right (by simp)]
        simp [hl_pos]
      exact revLexGt_asymm hwq ⟨u.length, hagree_u, hq_lt_w⟩
  have hv_pre : ∀ i < u.length, v.1[i]! = u[i]! := fun i hi ↦ by
    rw [getElem!_pos v.1 i (by omega), ← dyadicFinRep_of_lt_pred (by omega : i + 1 < v.1.length)]
    rcases lt_or_eq_of_le (Nat.le_pred_of_lt hi) with hi' | rfl
    · exact hq_pre i hi'
    · exact hq_last
  have hv_len : l ≤ v.1[u.length]! := by
    have hle_wq : w u.length ≤ q u.length := by
      rcases hwq with ⟨r, hr, hlt⟩
      rcases lt_trichotomy r u.length with hr' | rfl | hr'
      · have hagree_r : w r = q r := by
          rcases lt_or_eq_of_le (Nat.le_pred_of_lt hr') with hr'' | rfl
          · have hr''' : r < u.length - 1 := hr''
            rw [hagree_pre r hr''', dyadicFinRep_of_lt_pred (by omega : r + 1 < u.length),
              ← getElem!_pos u r (by omega), ← hq_pre r hr''']
          · change w (u.length - 1) = q (u.length - 1)
            rw [hq_last]; dsimp only [w]
            rw [tailConstSeq_of_lt
                (by simp only [List.length_append, List.length_singleton]; omega),
              List.getElem_append_left (by omega), getElem!_pos u _ (by omega)]
        exact absurd hagree_r hlt.ne
      · exact hlt.le
      · exact (hr _ hr').le
    have hw_u : w u.length = l + 1 := by
      dsimp only [w]; rw [tailConstSeq_of_lt (by simp), List.getElem_append_right (by simp)]; simp
    rw [getElem!_pos v.1 u.length hlen_gt]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlen_gt) with hlen_eq | hlen_gt'
    · have hql : q u.length = v.1[u.length]'(by omega) + 1 := by
        dsimp only [q]; simpa [← hlen_eq] using dyadicFinRep_last v.2.1
      omega
    · dsimp only [q] at hle_wq; rw [dyadicFinRep_of_lt_pred hlen_gt'] at hle_wq; omega
  exact ⟨hv_pre, hlen_gt, hv_len⟩

private lemma jumpFn_tau_tailConstSeq_sub_le {n : ℕ} (hn : 1 ≤ n) {u : List ℕ} (hu : u ≠ [])
    (hu1 : ∀ c ∈ u, 1 ≤ c) (l : ℕ) :
    jumpFn n (tau (tailConstSeq (u ++ [l + 1]) 1)) - jumpFn n (tau (dyadicFinRep u)) -
        jumpWeight n (tau (dyadicFinRep u)) ≤
      (2 * (n : ℝ) * Real.exp (((n : ℝ) + 2) * (n : ℝ)) * ((n : ℝ) + 2)⁻¹ ^ (u.sum + l)) /
        (1 - 2 * ((n : ℝ) + 2)⁻¹) := by
  classical
  let x₀ := tau (dyadicFinRep u); let w := tailConstSeq (u ++ [l + 1]) 1
  have hu' : ∀ c ∈ u ++ [l + 1], 1 ≤ c := fun c hc ↦ by
    rw [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl <;> [exact hu1 c hc; omega]
  have hw_mem : w ∈ infIndexSet := tailConstSeq_mem_infIndexSet hu' le_rfl
  have hk_mem : dyadicFinRep u ∈ infIndexSet := dyadicFinRep_mem_infIndexSet hu1
  have hlt_x₀w : x₀ < tau w :=
    (tau_lt_tau_iff hw_mem hk_mem).mp (revLexGt_tailConstSeq_dyadicFinRep hu l)
  have hsum_ite : ∀ (P : ℝ → Prop) [DecidablePred P],
      Summable (fun z : ℝ ↦ if P z then jumpWeight n z else 0) := fun P _ ↦
    Summable.of_nonneg_of_le (fun z ↦ by split_ifs <;> [exact jumpWeight_nonneg n z; exact le_rfl])
      (fun z ↦ by split_ifs <;> [exact le_rfl; exact jumpWeight_nonneg n z]) (summable_jumpWeight n)
  have hsub_eq : jumpFn n (tau w) - jumpFn n x₀ - jumpWeight n x₀ =
      ∑' z : ℝ, if x₀ < z ∧ z < tau w then jumpWeight n z else 0 := by
    rw [jumpFn_sub_jumpFn_of_le n hlt_x₀w.le]
    have hsplit : (fun z : ℝ ↦ if x₀ ≤ z ∧ z < tau w then jumpWeight n z else 0) =
        fun z ↦ (if z = x₀ then jumpWeight n z else 0) +
          (if x₀ < z ∧ z < tau w then jumpWeight n z else 0) := funext fun z ↦ by
      rcases lt_trichotomy z x₀ with hlt | rfl | hgt
      · simp [hlt.ne, hlt.not_ge, hlt.not_gt]
      · simp [hlt_x₀w]
      · simp [hgt, hgt.le, hgt.ne']
    rw [hsplit, (hsum_ite (· = x₀)).tsum_add (hsum_ite (fun z ↦ x₀ < z ∧ z < tau w)),
      tsum_ite_eq]; ring
  let P : PosList → Prop := fun v ↦ x₀ < tau (dyadicFinRep v.1) ∧ tau (dyadicFinRep v.1) < tau w
  have hv_prop : ∀ v : PosList, P v → (∀ i < u.length, v.1[i]! = u[i]!) ∧
      u.length < v.1.length ∧ l ≤ v.1[u.length]! := fun _ h ↦
    dyadic_between_tailConstSeq_prefix_props hu hu1 l h.1 h.2
  let q : ℝ := ((n : ℝ) + 2)⁻¹
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 / 2 := q_inv_lt_half hn
  let C : ℝ := 2 * (n : ℝ) * Real.exp (((n : ℝ) + 2) * (n : ℝ))
  let ι : {v : PosList // P v} → ℕ × Option PosList := fun v ↦
    (v.1.1[u.length]! - l, listToOption (v.1.1.drop (u.length + 1))
      fun c hc ↦ v.1.2.2 c (List.mem_of_mem_drop hc))
  have hι_inj : Function.Injective ι := by
    rintro ⟨⟨v₁, hv₁_ne, hv₁_1⟩, hP₁⟩ ⟨⟨v₂, hv₂_ne, hv₂_1⟩, hP₂⟩ heq
    obtain ⟨hpre₁, hlen₁, hl₁⟩ := hv_prop ⟨v₁, hv₁_ne, hv₁_1⟩ hP₁
    obtain ⟨hpre₂, hlen₂, hl₂⟩ := hv_prop ⟨v₂, hv₂_ne, hv₂_1⟩ hP₂
    change u.length < v₁.length at hlen₁
    change u.length < v₂.length at hlen₂
    dsimp only at hl₁ hl₂
    have ha_eq : v₁[u.length]! = v₂[u.length]! := by
      have h1 := congrArg Prod.fst heq; dsimp only [ι] at h1
      rw [getElem!_pos v₁ u.length hlen₁] at hl₁ h1 ⊢
      rw [getElem!_pos v₂ u.length hlen₂] at hl₂ h1 ⊢
      omega
    have hdrop_eq : v₁.drop (u.length + 1) = v₂.drop (u.length + 1) :=
      listToOption_eq_imp (fun c hc ↦ hv₁_1 c (List.mem_of_mem_drop hc))
        (fun c hc ↦ hv₂_1 c (List.mem_of_mem_drop hc)) (congrArg Prod.snd heq)
    have hlen_eq : v₁.length = v₂.length := by
      have := congrArg List.length hdrop_eq; simp only [List.length_drop] at this; omega
    refine Subtype.ext (Subtype.ext (List.ext_getElem hlen_eq fun i hi₁ hi₂ ↦ ?_))
    dsimp only at hi₁ hi₂
    rcases lt_trichotomy i u.length with hi | rfl | hi
    · rw [← getElem!_pos v₁ i hi₁, ← getElem!_pos v₂ i hi₂, hpre₁ i hi, hpre₂ i hi]
    · rw [← getElem!_pos v₁ u.length hi₁, ← getElem!_pos v₂ u.length hi₂, ha_eq]
    · have hd1 : (v₁.drop (u.length + 1))[i - (u.length + 1)]'(by
          rw [List.length_drop]; omega) = v₁[i] := by
        rw [List.getElem_drop]; congr 1; omega
      have hd2 : (v₂.drop (u.length + 1))[i - (u.length + 1)]'(by
          rw [List.length_drop]; omega) = v₂[i] := by
        rw [List.getElem_drop]; congr 1; omega
      rw [← hd1, ← hd2]; simp [hdrop_eq]
  have hsum_eq_v : ∀ v : {v : PosList // P v},
      v.1.1.sum = u.sum + l + ((ι v).1 + Option.elim (ι v).2 0 (fun w' ↦ w'.1.sum)) := by
    intro ⟨⟨v, hv_ne, hv_1⟩, hP⟩; obtain ⟨hpre_v, hlen_v, hl_v⟩ := hv_prop ⟨v, hv_ne, hv_1⟩ hP
    dsimp only at hpre_v hlen_v hl_v
    have htake : (v.take (u.length + 1)).sum = u.sum + v[u.length]! := by
      have h1 : v.take (u.length + 1) = List.ofFn fun i : Fin (u.length + 1) ↦ v[i.1]! := by
        refine List.ext_getElem (by
          rw [List.length_take_of_le (Nat.succ_le_of_lt hlen_v), List.length_ofFn])
          fun i _ hi₂ ↦ ?_
        have hi_lt : i < u.length + 1 := by simpa using hi₂
        rw [List.getElem_ofFn, List.getElem_take]; exact (getElem!_pos v i (by omega)).symm
      rw [h1, List.sum_ofFn, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [Fin.sum_univ_eq_sum_range]
      have hu_ofFn : u = List.ofFn fun i : Fin u.length ↦ u[i.1]! :=
        List.ext_getElem (by simp) fun i hi₁ _ ↦ by
          simp only [List.getElem_ofFn]; exact (getElem!_pos u i (by simpa using hi₁)).symm
      have hpre_sum : ∑ i ∈ Finset.range u.length, v[i]! = u.sum := by
        rw [Finset.sum_congr rfl fun i hi ↦ hpre_v i (Finset.mem_range.mp hi)]
        conv_rhs => rw [hu_ofFn, List.sum_ofFn, Fin.sum_univ_eq_sum_range]
      linarith
    have hopt : Option.elim (ι ⟨⟨v, hv_ne, hv_1⟩, hP⟩).2 0 (fun w' ↦ w'.1.sum) =
        (v.drop (u.length + 1)).sum := listToOption_sum fun c hc ↦ hv_1 c (List.mem_of_mem_drop hc)
    rw [show v.sum = (v.take (u.length + 1)).sum + (v.drop (u.length + 1)).sum from by
        conv_lhs => rw [← List.take_append_drop (u.length + 1) v, List.sum_append],
      htake, hopt]
    dsimp only [ι]; rw [getElem!_pos v u.length hlen_v] at hl_v ⊢; omega
  have hsub_list : (∑' z : ℝ, if x₀ < z ∧ z < tau w then jumpWeight n z else 0) =
      ∑' v : {v : PosList // P v}, jumpWeight n (tau (dyadicFinRep v.1.1)) := by
    have h1 : (∑' z : ℝ, if x₀ < z ∧ z < tau w then jumpWeight n z else 0) =
        ∑' z : (tau '' dyadicIndexSet), if x₀ < z.1 ∧ z.1 < tau w then jumpWeight n z.1 else 0 := by
      rw [← tsum_subtype_eq_of_support_subset]; intro z hz; by_contra hnot
      exact hz (by simp [jumpWeight_eq_zero_of_notMem n hnot])
    have hsupp : Function.support (fun v : PosList ↦
        if P v then jumpWeight n (tau (dyadicFinRep v.1)) else 0) ⊆ {v | P v} := fun v hv ↦ by
      by_contra hnot; exact hv (ite_eq_right hnot)
    have h2 : (∑' v : PosList, if P v then jumpWeight n (tau (dyadicFinRep v.1)) else 0) =
        ∑' v : {v : PosList // P v}, jumpWeight n (tau (dyadicFinRep v.1.1)) := by
      rw [← tsum_subtype_eq_of_support_subset hsupp]; exact tsum_congr fun v ↦ ite_eq_left v.2
    rw [h1, ← tauDyadicEquiv.tsum_eq]; exact h2
  have hprod_sum := prod_nat_option_dyadic_summable_and_tsum hq0 hq1
  have hsum_P : Summable (fun v : {v : PosList // P v} ↦ jumpWeight n (tau (dyadicFinRep v.1.1))) :=
    (tauDyadicEquiv.summable_iff.mpr ((summable_jumpWeight n).subtype _)).subtype P
  have hterm_le : ∀ v : {v : PosList // P v}, jumpWeight n (tau (dyadicFinRep v.1.1)) ≤
      (C * q ^ (u.sum + l)) * q ^ ((ι v).1 + Option.elim (ι v).2 0 (fun w' ↦ w'.1.sum)) :=
    fun v ↦ by
      calc jumpWeight n (tau (dyadicFinRep v.1.1))
          ≤ C / ((n : ℝ) + 2) ^ (u.sum + l +
              ((ι v).1 + Option.elim (ι v).2 0 (fun w' ↦ w'.1.sum))) := by
            simpa [C, hsum_eq_v v] using (jumpWeight_bounds hn v.1.2.1 v.1.2.2).2
        _ = (C * q ^ (u.sum + l)) * q ^ ((ι v).1 + Option.elim (ι v).2 0 (fun w' ↦ w'.1.sum)) := by
            simp only [q, div_eq_mul_inv, inv_pow, pow_add]; ring
  rw [hsub_eq, hsub_list]
  calc ∑' v : {v : PosList // P v}, jumpWeight n (tau (dyadicFinRep v.1.1))
      ≤ ∑' v : {v : PosList // P v}, (C * q ^ (u.sum + l)) *
          q ^ ((ι v).1 + Option.elim (ι v).2 0 (fun w' ↦ w'.1.sum)) :=
        hsum_P.tsum_le_tsum hterm_le ((hprod_sum.1.comp_injective hι_inj).mul_left _)
    _ = (C * q ^ (u.sum + l)) * ∑' v : {v : PosList // P v},
          q ^ ((ι v).1 + Option.elim (ι v).2 0 (fun w' ↦ w'.1.sum)) := tsum_mul_left
    _ ≤ (C * q ^ (u.sum + l)) * (1 / (1 - 2 * q)) := by
        rw [← hprod_sum.2]
        exact mul_le_mul_of_nonneg_left
          (tsum_comp_le_tsum_of_inj hprod_sum.1 (fun _ ↦ by positivity) hι_inj) (by positivity)
    _ = (2 * (n : ℝ) * Real.exp (((n : ℝ) + 2) * (n : ℝ)) * ((n : ℝ) + 2)⁻¹ ^ (u.sum + l)) /
          (1 - 2 * ((n : ℝ) + 2)⁻¹) := by dsimp only [C, q]; ring

/-- Continuity of $G_n$ at every dyadic rational $x_0 \in \tau(\widehat{\mathcal{T}}^R)$
(Theorem 4.5). -/
theorem continuousAt_contDeformFn_of_mem_dyadic (n : ℕ) {x₀ : ℝ}
    (hx₀ : x₀ ∈ tau '' dyadicIndexSet) : ContinuousAt (contDeformFn n) x₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact continuousAt_const.congr (Eventually.of_forall fun x ↦ (contDeformFn_zero x).symm)
  · obtain ⟨k₀, hk₀, htau⟩ := hx₀
    obtain ⟨u, hu, hu1, rfl⟩ := exists_dyadicFinRep_of_mem_dyadicIndexSet hk₀
    subst htau
    have hx_mem : tau (dyadicFinRep u) ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨tau_pos_of_mem (dyadicFinRep_mem_infIndexSet hu1), (tau_lt_one_of_dyadic hk₀).le⟩
    have hleft : ContinuousWithinAt (contDeformFn n) (Set.Iio (tau (dyadicFinRep u)))
        (tau (dyadicFinRep u)) :=
      (continuousWithinAt_deformFn_Iio_of_mem_Ioc n hx_mem).add
        (continuousWithinAt_jumpFn_Iio n (tau (dyadicFinRep u)))
    have hright : ContinuousWithinAt (contDeformFn n) (Set.Ioi (tau (dyadicFinRep u)))
        (tau (dyadicFinRep u)) := by
      rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      let C₁ : ℝ := ((n : ℝ) * (1 + eFn n 1 + Real.exp (n : ℝ))) * Real.exp (2 * (n : ℝ))
      let C₂ : ℝ := 2 * (n : ℝ) * Real.exp (((n : ℝ) + 2) * (n : ℝ)) /
        (1 - 2 * ((n : ℝ) + 2)⁻¹)
      have htend1 : Tendsto (fun l : ℕ ↦ C₁ * (2 : ℝ)⁻¹ ^ (u.sum + (l + 1))) atTop (𝓝 0) := by
        rw [show (fun l : ℕ ↦ C₁ * (2 : ℝ)⁻¹ ^ (u.sum + (l + 1))) =
            fun l : ℕ ↦ (C₁ * (2 : ℝ)⁻¹ ^ (u.sum + 1)) * (2 : ℝ)⁻¹ ^ l from funext fun l ↦ by
          rw [show u.sum + (l + 1) = (u.sum + 1) + l by omega, pow_add]; ring]
        simpa only [mul_zero] using (tendsto_const_nhds (x := C₁ * (2 : ℝ)⁻¹ ^ (u.sum + 1))).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num))
      have htend2 : Tendsto (fun l : ℕ ↦ C₂ * ((n : ℝ) + 2)⁻¹ ^ (u.sum + l)) atTop (𝓝 0) := by
        have hq1 : ((n : ℝ) + 2)⁻¹ < 1 := (q_inv_lt_half hn).trans (by norm_num)
        simpa [pow_add, mul_assoc] using
          ((tendsto_const_nhds (x := C₂ * ((n : ℝ) + 2)⁻¹ ^ u.sum)).mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq1))
      obtain ⟨l, hl1, hl2⟩ :=
        (((tendsto_order.1 htend1).2 (ε / 2) (half_pos hε)).and
          ((tendsto_order.1 htend2).2 (ε / 2) (half_pos hε))).exists
      obtain ⟨δ, hδ, hstab⟩ := eventually_tauInv_eq_right_dyadic hu hu1 l
      have hx1 : tau (dyadicFinRep u) < 1 := tau_lt_one_of_dyadic hk₀
      refine ⟨min δ (1 - tau (dyadicFinRep u)), lt_min hδ (sub_pos.mpr hx1),
        fun y hy_gt hy_dist ↦ ?_⟩
      rw [Real.dist_eq] at hy_dist ⊢
      have hy_ub : y < tau (dyadicFinRep u) + δ := by
        linarith [(abs_lt.mp (hy_dist.trans_le (min_le_left _ _))).2]
      have hy1 : y ≤ 1 := by
        linarith [(abs_lt.mp (hy_dist.trans_le (min_le_right _ _))).2]
      obtain ⟨hpre_y, hl_y⟩ := hstab y hy_gt hy_ub hy1
      let w := tailConstSeq (u ++ [l + 1]) 1
      have hu' : ∀ c ∈ u ++ [l + 1], 1 ≤ c := fun c hc ↦ by
        rw [List.mem_append, List.mem_singleton] at hc
        rcases hc with hc | rfl <;> [exact hu1 c hc; omega]
      have hw_mem : w ∈ infIndexSet := tailConstSeq_mem_infIndexSet hu' le_rfl
      have hy_mem : tauInv y ∈ infIndexSet := tauInv_mem_infIndexSet y
      have hle_wy : ∀ i, w i ≤ tauInv y i := fun i ↦ by
        rcases lt_trichotomy i u.length with hi | rfl | hi
        · dsimp only [w]
          rw [tailConstSeq_of_lt (by simp; omega), List.getElem_append_left hi,
            ← getElem!_pos u i hi, hpre_y i hi]
        · have hwu : w u.length = l + 1 := by
            dsimp only [w]
            rw [tailConstSeq_of_lt (by simp), List.getElem_append_right (by simp)]; simp
          rw [hwu]; omega
        · dsimp only [w]; rw [tailConstSeq_of_le (by simp; omega)]; exact hy_mem i
      have hy_le_w : y ≤ tau w := by
        have := tau_antitone_pointwise hw_mem hy_mem hle_wy
        rwa [tau_tauInv ⟨hx_mem.1.trans hy_gt, hy1⟩] at this
      have hF_lo : rationalDeform n u < deformFn n y := by
        have hu_eq : u = List.ofFn fun i : Fin u.length ↦ tauInv y i :=
          List.ext_getElem (by simp) fun i hi _ ↦ by
            simp only [List.getElem_ofFn]; rw [hpre_y i (by simpa using hi), getElem!_pos u i]
        rw [deformFn_def]; conv_lhs => rw [hu_eq]
        exact rationalDeform_prefix_lt_eta hn hy_mem u.length
      have hF_hi : deformFn n y ≤ eta n w := by
        rw [deformFn_def]; exact eta_antitone_pointwise n hw_mem hy_mem hle_wy
      have hH_lo : jumpFn n (tau (dyadicFinRep u)) + jumpWeight n (tau (dyadicFinRep u)) ≤
          jumpFn n y := by
        have hsum_ite : Summable (fun z : ℝ ↦
            if tau (dyadicFinRep u) ≤ z ∧ z < y then jumpWeight n z else 0) :=
          Summable.of_nonneg_of_le
            (fun z ↦ by split_ifs <;> [exact jumpWeight_nonneg n z; exact le_rfl])
            (fun z ↦ by split_ifs <;> [exact le_rfl; exact jumpWeight_nonneg n z])
            (summable_jumpWeight n)
        have hterm := hsum_ite.le_tsum (tau (dyadicFinRep u)) (fun z _ ↦ by
          split_ifs <;> [exact jumpWeight_nonneg n z; exact le_rfl])
        rw [ite_eq_left ⟨le_rfl, hy_gt⟩, ← jumpFn_sub_jumpFn_of_le n hy_gt.le] at hterm
        linarith
      have hH_hi : jumpFn n y ≤ jumpFn n (tau w) := jumpFn_monotone n hy_le_w
      have hgap1 : eta n w - rationalDeform n u < ε / 2 :=
        (eta_tailConstSeq_append_singleton_one_sub_rationalDeform_le n hu1
          (by omega : 1 ≤ l + 1)).trans_lt hl1
      have hgap2 : jumpFn n (tau w) - jumpFn n (tau (dyadicFinRep u)) -
          jumpWeight n (tau (dyadicFinRep u)) < ε / 2 := by
        dsimp only [C₂] at hl2
        have hle := jumpFn_tau_tailConstSeq_sub_le hn hu hu1 l
        have hmul : 2 * (n : ℝ) * Real.exp (((n : ℝ) + 2) * (n : ℝ)) *
            ((n : ℝ) + 2)⁻¹ ^ (u.sum + l) / (1 - 2 * ((n : ℝ) + 2)⁻¹) =
            2 * (n : ℝ) * Real.exp (((n : ℝ) + 2) * (n : ℝ)) / (1 - 2 * ((n : ℝ) + 2)⁻¹) *
              ((n : ℝ) + 2)⁻¹ ^ (u.sum + l) := by ring
        linarith
      have heta_eq : eta n (dyadicFinRep u) =
          rationalDeform n u + jumpWeight n (tau (dyadicFinRep u)) := by
        rw [jumpWeight_tau_dyadicFinRep_eq_sub n hu hu1]; ring
      rw [contDeformFn_def, contDeformFn_def, deformFn_tau n (dyadicFinRep_mem_infIndexSet hu1),
        heta_eq, abs_lt]
      constructor <;> linarith
    simpa [Set.Iic_union_Ici, continuousWithinAt_univ] using
      (continuousWithinAt_Iio_iff_Iic.mp hleft).union (continuousWithinAt_Ioi_iff_Ici.mp hright)

/-- **Theorem 4.5 (continuity)**: $G_n$ is continuous on $(0, 1]$. -/
theorem continuousOn_contDeformFn (n : ℕ) : ContinuousOn (contDeformFn n) (Set.Ioc (0 : ℝ) 1) := by
  intro x₀ hx₀
  by_cases hdyad : x₀ ∈ tau '' dyadicIndexSet
  · exact (continuousAt_contDeformFn_of_mem_dyadic n hdyad).continuousWithinAt
  · exact (continuousWithinAt_deformFn_of_notMem_dyadic n ⟨hx₀, hdyad⟩).add
      (continuousWithinAt_jumpFn_of_notMem_dyadic n ⟨hx₀, hdyad⟩)

private lemma contDeformFn_tau_dyadicFinRep_lt_append {n : ℕ} (hn : 1 ≤ n) {u : List ℕ}
    (hu : u ≠ []) (hu1 : ∀ c ∈ u, 1 ≤ c) {b : ℕ} (hb : 1 ≤ b) :
    contDeformFn n (tau (dyadicFinRep u)) < contDeformFn n (tau (dyadicFinRep (u ++ [b]))) := by
  have hub_ne : u ++ [b] ≠ [] := List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil b [])
  have hub1 : ∀ c ∈ u ++ [b], 1 ≤ c := fun c hc ↦ by
    rw [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl <;> [exact hu1 c hc; exact hb]
  let y₂ := tau (dyadicFinRep u); let y₁ := tau (dyadicFinRep (u ++ [b]))
  have hy_lt : y₂ < y₁ := tau_dyadicFinRep_lt_append hu hu1 hb
  have hH_ge : jumpWeight n y₂ ≤ jumpFn n y₁ - jumpFn n y₂ := by
    rw [jumpFn_sub_jumpFn_of_le n hy_lt.le]
    have hsum_ite : Summable (fun z : ℝ ↦ if y₂ ≤ z ∧ z < y₁ then jumpWeight n z else 0) :=
      Summable.of_nonneg_of_le
        (fun z ↦ by split_ifs <;> [exact jumpWeight_nonneg n z; exact le_rfl])
        (fun z ↦ by split_ifs <;> [exact le_rfl; exact jumpWeight_nonneg n z])
        (summable_jumpWeight n)
    simpa [hy_lt] using hsum_ite.le_tsum y₂ (fun z _ ↦ by
      split_ifs <;> [exact jumpWeight_nonneg n z; exact le_rfl])
  have hF2 : deformFn n y₂ = rationalDeform n u + jumpWeight n y₂ := by
    rw [deformFn_tau n (dyadicFinRep_mem_infIndexSet hu1),
      jumpWeight_tau_dyadicFinRep_eq_sub n hu hu1]; ring
  have hsum : (u ++ [b]).sum = u.sum + b := by simp
  have hdrop : (u ++ [b]).dropLast = u := List.dropLast_concat
  have hF1_gt : rationalDeform n u < deformFn n y₁ := by
    rw [deformFn_tau n (dyadicFinRep_mem_infIndexSet hub1), eta_dyadicFinRep n hub_ne hub1,
      rationalDeform_def, boxIntegral_cast hsum]
    have hcast_eq : rationalDeform n u = boxIntegral (u.sum + b) (fun z ↦
        rationalDeformIntegrand n u (fun i ↦ z (Fin.castAdd b i))) := by
      rw [rationalDeform_def,
        boxIntegral_castAdd (continuous_rationalDeformIntegrand n u).continuousOn]
    rw [← rationalDeform_def, hcast_eq, ← sub_pos]
    have hrew : (fun z : Fin (u.sum + b) → ℝ ↦
        rationalDeformIntegrand n (u ++ [b]).dropLast (fun i ↦ z (Fin.cast hsum
          (Fin.castLE (dropLast_sum_le_sum (u ++ [b])) i))) *
          eFn n (subProd (fun i ↦ z (Fin.cast hsum i)) (u ++ [b]).sum)) =
        fun z ↦ rationalDeformIntegrand n u (fun i ↦ z (Fin.castAdd b i)) *
          eFn n (subProd z (u.sum + b)) := funext fun z ↦ by
      have hrdi : ∀ (h1 : (u ++ [b]).dropLast.sum ≤ (u ++ [b]).sum),
          rationalDeformIntegrand n (u ++ [b]).dropLast
            (fun i ↦ z (Fin.cast hsum (Fin.castLE h1 i))) =
            rationalDeformIntegrand n u (fun i ↦ z (Fin.castAdd b i)) := by
        intro h1; revert h1; rw [hdrop]; intro _; rfl
      rw [congrArg₂ (· * ·) (hrdi _) (congrArg (eFn n)
        ((subProd_cast hsum z (u ++ [b]).sum).trans (congrArg (subProd z) hsum)))]
    have hcont1 : Continuous (fun z : Fin (u.sum + b) → ℝ ↦
        rationalDeformIntegrand n u (fun i ↦ z (Fin.castAdd b i)) *
          eFn n (subProd z (u.sum + b))) := by simp only [eFn_def]; fun_prop
    rw [hrew, ← boxIntegral_sub_fun (integrableOn_box_of_continuous hcont1)
      (integrableOn_box_of_continuous (by fun_prop))]
    refine boxIntegral_pos_of_continuousOn_nonneg_exists_pos
      (Continuous.continuousOn (by simp only [eFn_def]; fun_prop)) (fun z hz ↦ ?_)
      ⟨fun _ ↦ (1 / 2 : ℝ), fun _ _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
    · have h1 := rationalDeformIntegrand_nonneg_of_mem_box (n := n)
        (mem_box_iff.mpr fun i ↦ mem_box_iff.mp hz (Fin.castAdd b i))
      have h2 := one_le_eFn_of_nonneg n (subProd_nonneg_of_mem_box hz (u.sum + b))
      nlinarith
    · have h1 := one_le_rationalDeformIntegrand_of_mem_box (n := n) (k := u)
        (x := fun _ ↦ (1 / 2 : ℝ)) (mem_box_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩)
      have hpos_sub : 0 < subProd (fun _ : Fin (u.sum + b) ↦ (1 / 2 : ℝ)) (u.sum + b) := by
        rw [subProd_eq_prod_of_le _ le_rfl]; exact Finset.prod_pos fun _ _ ↦ by norm_num
      have h2 := one_lt_eFn_of_pos hn hpos_sub
      nlinarith
  rw [contDeformFn_def, contDeformFn_def]; linarith

private lemma contDeformFn_tau_dyadicFinRep_lt_append_list {n : ℕ} (hn : 1 ≤ n) :
    ∀ (w : List ℕ), w ≠ [] → (∀ c ∈ w, 1 ≤ c) → ∀ {u : List ℕ}, u ≠ [] → (∀ c ∈ u, 1 ≤ c) →
      contDeformFn n (tau (dyadicFinRep u)) < contDeformFn n (tau (dyadicFinRep (u ++ w)))
  | [], hw, _, _, _, _ => absurd rfl hw
  | [b], _, hw1, u, hu, hu1 =>
    contDeformFn_tau_dyadicFinRep_lt_append hn hu hu1 (hw1 b (List.mem_singleton.mpr rfl))
  | b :: c :: t, _, hw1, u, hu, hu1 => by
    have hb : 1 ≤ b := hw1 b List.mem_cons_self
    have hct_ne : c :: t ≠ [] := List.cons_ne_nil c t
    have hct1 : ∀ x ∈ c :: t, 1 ≤ x := fun x hx ↦ hw1 x (List.mem_cons_of_mem b hx)
    have hub_ne : u ++ [b] ≠ [] := List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil b [])
    have hub1 : ∀ x ∈ u ++ [b], 1 ≤ x := fun x hx ↦ by
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl <;> [exact hu1 x hx; exact hb]
    have h1 := contDeformFn_tau_dyadicFinRep_lt_append hn hu hu1 hb
    have h2 := contDeformFn_tau_dyadicFinRep_lt_append_list hn (c :: t) hct_ne hct1 hub_ne hub1
    rw [List.append_assoc, List.singleton_append] at h2
    exact h1.trans h2

private lemma contDeformFn_tau_dyadicFinRep_lt_of_prefix_le {n : ℕ} (hn : 1 ≤ n) {u v : List ℕ}
    (hu1 : ∀ c ∈ u, 1 ≤ c) (hv : v ≠ []) (hv1 : ∀ c ∈ v, 1 ≤ c)
    (hlt : tau (dyadicFinRep v) < tau (dyadicFinRep u))
    (hle : ∀ i : Fin v.length, dyadicFinRep u i.1 ≤ v[i.1]) :
    contDeformFn n (tau (dyadicFinRep v)) < contDeformFn n (tau (dyadicFinRep u)) := by
  let y_u := tau (dyadicFinRep u); let y_v := tau (dyadicFinRep v)
  have hH_ge : jumpWeight n y_v ≤ jumpFn n y_u - jumpFn n y_v := by
    rw [jumpFn_sub_jumpFn_of_le n hlt.le]
    have hsum_ite : Summable (fun z : ℝ ↦ if y_v ≤ z ∧ z < y_u then jumpWeight n z else 0) :=
      Summable.of_nonneg_of_le
        (fun z ↦ by split_ifs <;> [exact jumpWeight_nonneg n z; exact le_rfl])
        (fun z ↦ by split_ifs <;> [exact le_rfl; exact jumpWeight_nonneg n z])
        (summable_jumpWeight n)
    have hterm := hsum_ite.le_tsum y_v (fun z _ ↦ by
      split_ifs <;> [exact jumpWeight_nonneg n z; exact le_rfl])
    rwa [ite_eq_left ⟨le_rfl, hlt⟩] at hterm
  have hFv : deformFn n y_v = rationalDeform n v + jumpWeight n y_v := by
    rw [deformFn_tau n (dyadicFinRep_mem_infIndexSet hv1),
      jumpWeight_tau_dyadicFinRep_eq_sub n hv hv1]; ring
  let m : List ℕ := List.ofFn fun i : Fin v.length ↦ dyadicFinRep u i.1
  have hle_mv : rationalDeform n v ≤ rationalDeform n m :=
    rationalDeform_le_of_length_eq_le n (by simp [m]) (fun i ↦ by
      simpa [m, finCongr] using hle ⟨i.1, by simpa [m] using i.isLt⟩)
  have hm_lt : rationalDeform n m < deformFn n y_u := by
    rw [deformFn_tau n (dyadicFinRep_mem_infIndexSet hu1)]
    exact rationalDeform_prefix_lt_eta hn (dyadicFinRep_mem_infIndexSet hu1) v.length
  rw [contDeformFn_def, contDeformFn_def]; linarith

private lemma strictMonoOn_contDeformFn_dyadic {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (contDeformFn n) (tau '' dyadicIndexSet) := by
  intro x₂ hx₂ x₁ hx₁ hlt
  obtain ⟨k₀, hk₀, rfl⟩ := hx₁; obtain ⟨l₀, hl₀, rfl⟩ := hx₂
  obtain ⟨u, hu, hu1, rfl⟩ := exists_dyadicFinRep_of_mem_dyadicIndexSet hk₀
  obtain ⟨v, hv, hv1, rfl⟩ := exists_dyadicFinRep_of_mem_dyadicIndexSet hl₀
  let k := dyadicFinRep u; let l := dyadicFinRep v
  have hk_mem := dyadicFinRep_mem_infIndexSet hu1; have hl_mem := dyadicFinRep_mem_infIndexSet hv1
  obtain ⟨r₀, hpre, hlt_r⟩ := (tau_lt_tau_iff hk_mem hl_mem).mpr hlt
  have hr₀_v : r₀ < v.length := by
    by_contra hle_v
    have hl1 : dyadicFinRep v r₀ = 1 := dyadicFinRep_of_le (Nat.le_of_not_lt hle_v)
    have hk1 := hk_mem r₀
    omega
  rcases lt_or_ge r₀ (u.length - 1) with hr_lt | hr_ge
  · let p := u.take (r₀ + 1); let w := u.drop (r₀ + 1)
    have hp_ne : p ≠ [] := by
      intro h; have := congrArg List.length h
      simp [p, List.length_take_of_le (by omega : r₀ + 1 ≤ u.length)] at this
    have hp1 : ∀ c ∈ p, 1 ≤ c := fun c hc ↦ hu1 c (List.mem_of_mem_take hc)
    have hw_ne : w ≠ [] := by
      intro h; have := congrArg List.length h; simp [w] at this; omega
    have hw1 : ∀ c ∈ w, 1 ≤ c := fun c hc ↦ hu1 c (List.mem_of_mem_drop hc)
    have hpu_eq : p ++ w = u := List.take_append_drop (r₀ + 1) u
    have hG_pu : contDeformFn n (tau (dyadicFinRep p)) < contDeformFn n (tau k) := by
      have := contDeformFn_tau_dyadicFinRep_lt_append_list hn w hw_ne hw1 hp_ne hp1
      rwa [hpu_eq] at this
    have hp_len : p.length = r₀ + 1 := List.length_take_of_le (by omega)
    by_cases hv_eq_p : v = p
    · rwa [hv_eq_p]
    · have hvp_lt : tau l < tau (dyadicFinRep p) := by
        refine (tau_lt_tau_iff (dyadicFinRep_mem_infIndexSet hp1) hl_mem).mp ?_
        have hle_all : ∀ i, dyadicFinRep p i ≤ l i := fun i ↦ by
          rcases lt_trichotomy i r₀ with hi | h_eq | hi
          · rw [dyadicFinRep_of_lt_pred (by omega), List.getElem_take,
              ← dyadicFinRep_of_lt_pred (by omega : i + 1 < u.length), hpre i hi]
          · subst h_eq
            rw [show dyadicFinRep p i = p[i]'(by omega) + 1 by
                  simpa [hp_len] using dyadicFinRep_last hp_ne,
                List.getElem_take, ← dyadicFinRep_of_lt_pred (by omega : i + 1 < u.length)]
            exact hlt_r
          · rw [dyadicFinRep_of_le (by omega)]; exact hl_mem i
        have hne_pl : dyadicFinRep p ≠ l := fun heq ↦
          hv_eq_p (dyadicFinRep_injOn hv1 hp1 heq.symm)
        exact revLexGt_of_le_ne hle_all hne_pl
      have hle_v : ∀ i : Fin v.length, dyadicFinRep p i.1 ≤ v[i.1] := fun i ↦ by
        rcases lt_trichotomy i.1 r₀ with hi | h_eq | hi
        · rw [dyadicFinRep_of_lt_pred (by omega), List.getElem_take,
            ← dyadicFinRep_of_lt_pred (by omega : i.1 + 1 < u.length), hpre i.1 hi,
            dyadicFinRep_of_lt_pred (by omega : i.1 + 1 < v.length)]
        · suffices dyadicFinRep p r₀ ≤ v[r₀]'(by omega) by simpa only [h_eq] using this
          rw [show dyadicFinRep p r₀ = p[r₀]'(by omega) + 1 by
                simpa [hp_len] using dyadicFinRep_last hp_ne, List.getElem_take]
          have hkr : k r₀ = u[r₀]'(by omega) := dyadicFinRep_of_lt_pred (by omega)
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr₀_v) with hlen_v | hlt_v
          · have hv_ne_r : v[r₀]'(by omega) ≠ u[r₀]'(by omega) := by
              intro heq; apply hv_eq_p; refine List.ext_getElem (by omega) fun j hj₁ hj₂ ↦ ?_
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : j < r₀ + 1)) with hj | hj_eq
              · rw [← dyadicFinRep_of_lt_pred (by omega : j + 1 < v.length),
                  ← hpre j hj, dyadicFinRep_of_lt_pred (by omega : j + 1 < u.length)]
                dsimp only [p]; rw [List.getElem_take]
              · suffices v[r₀]'(by omega) = p[r₀]'(by omega) by simpa only [hj_eq] using this
                dsimp only [p]; rw [List.getElem_take]; exact heq
            have hl_last : l r₀ = v[r₀]'(by omega) + 1 := by
              simpa [← show v.length - 1 = r₀ by omega] using dyadicFinRep_last hv
            change k r₀ < l r₀ at hlt_r; omega
          · have hlr : l r₀ = v[r₀]'(by omega) := dyadicFinRep_of_lt_pred hlt_v
            change k r₀ < l r₀ at hlt_r; omega
        · rw [dyadicFinRep_of_le (by omega)]; exact hv1 _ (List.getElem_mem i.isLt)
      exact (contDeformFn_tau_dyadicFinRep_lt_of_prefix_le hn hp1 hv hv1 hvp_lt hle_v).trans
        hG_pu
  · have hle_v : ∀ i : Fin v.length, k i.1 ≤ v[i.1] := fun i ↦ by
      rcases lt_or_ge i.1 (u.length - 1) with hi | hi
      · rw [show k i.1 = dyadicFinRep v i.1 from hpre i.1 (by omega),
          dyadicFinRep_of_lt_pred (by omega : i.1 + 1 < v.length)]
      · rcases eq_or_lt_of_le hi with hi_eq | hi_gt
        · suffices k (u.length - 1) ≤ v[u.length - 1]'(by omega) by
            simpa only [← hi_eq] using this
          rcases lt_or_eq_of_le hr_ge with hr_gt | hr_eq
          · have hkeq : k (u.length - 1) = dyadicFinRep v (u.length - 1) := hpre _ hr_gt
            have hlen_gt : (u.length - 1) + 1 < v.length := by omega
            rw [hkeq, dyadicFinRep_of_lt_pred hlen_gt]
          · suffices k r₀ ≤ v[r₀]'(by omega) by simpa only [hr_eq] using this
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr₀_v) with hlen_v | hlt_v
            · have hl_last : l r₀ = v[r₀]'(by omega) + 1 := by
                simpa [← show v.length - 1 = r₀ by omega] using dyadicFinRep_last hv
              change k r₀ < l r₀ at hlt_r; omega
            · rw [dyadicFinRep_of_lt_pred hlt_v] at hlt_r; exact hlt_r.le
        · dsimp only [k]; rw [dyadicFinRep_of_le (by omega)]; exact hv1 _ (List.getElem_mem i.isLt)
    exact contDeformFn_tau_dyadicFinRep_lt_of_prefix_le hn hu1 hv hv1 hlt hle_v

/-- **Theorem 4.5 (strict monotonicity)**: for $n \ge 1$, $G_n$ is strictly increasing on
$(0, 1]$. -/
theorem strictMonoOn_contDeformFn {n : ℕ} (hn : 1 ≤ n) :
    StrictMonoOn (contDeformFn n) (Set.Ioc (0 : ℝ) 1) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  obtain ⟨m₀, hm₀_d, hx₁m₀, hm₀x₂⟩ := dense_tau_dyadicIndexSet x₁ x₂ hx₁.1.le hlt hx₂.2
  obtain ⟨m₁, hm₁_d, hx₁m₁, hm₁m₀⟩ :=
    dense_tau_dyadicIndexSet x₁ m₀ hx₁.1.le hx₁m₀ (hm₀x₂.le.trans hx₂.2)
  obtain ⟨m₂, hm₂_d, hm₀m₂, hm₂x₂⟩ :=
    dense_tau_dyadicIndexSet m₀ x₂ (hx₁.1.le.trans hx₁m₀.le) hm₀x₂ hx₂.2
  have hm₁m₂_lt : m₁ < m₂ := hm₁m₀.trans hm₀m₂
  have hmid : contDeformFn n m₁ < contDeformFn n m₂ :=
    strictMonoOn_contDeformFn_dyadic hn hm₁_d hm₂_d hm₁m₂_lt
  have hm₁_mem : m₁ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨hx₁.1.trans hx₁m₁, (hm₁m₂_lt.trans hm₂x₂).le.trans hx₂.2⟩
  have hm₂_mem : m₂ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨(hx₁.1.trans hx₁m₁).trans hm₁m₂_lt, hm₂x₂.le.trans hx₂.2⟩
  have hle1 : contDeformFn n x₁ ≤ contDeformFn n m₁ := by
    have hex : ∀ r : ℕ, ∃ d : ℝ, d ∈ tau '' dyadicIndexSet ∧ x₁ < d ∧
        d < min m₁ (x₁ + ((r : ℝ) + 1)⁻¹) := fun r ↦
      dense_tau_dyadicIndexSet x₁ (min m₁ (x₁ + ((r : ℝ) + 1)⁻¹)) hx₁.1.le
        (lt_min hx₁m₁ (by linarith [show (0 : ℝ) < ((r : ℝ) + 1)⁻¹ by positivity]))
        ((min_le_left _ _).trans hm₁_mem.2)
    choose d hd_dyad hd_gt hd_lt using hex
    have hup : Tendsto (fun r : ℕ ↦ x₁ + ((r : ℝ) + 1)⁻¹) atTop (𝓝 x₁) := by
      simpa using tendsto_const_nhds (x := x₁) |>.add
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun r : ℕ ↦ (1 : ℝ) / (r + 1)) atTop (𝓝 0))
    have hd_tend : Tendsto d atTop (𝓝[Set.Ioc (0 : ℝ) 1] x₁) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.squeeze' hup (Eventually.of_forall fun r ↦ (hd_gt r).le)
          (Eventually.of_forall fun r ↦ (hd_lt r).le.trans (min_le_right _ _)),
        Eventually.of_forall fun r ↦ ⟨hx₁.1.trans (hd_gt r),
          (hd_lt r).le.trans ((min_le_left _ _).trans hm₁_mem.2)⟩⟩
    exact le_of_tendsto ((continuousOn_contDeformFn n x₁ hx₁).tendsto.comp hd_tend)
      (Eventually.of_forall fun r ↦
        (strictMonoOn_contDeformFn_dyadic hn (hd_dyad r) hm₁_d
          ((hd_lt r).trans_le (min_le_left _ _))).le)
  have hle2 : contDeformFn n m₂ ≤ contDeformFn n x₂ := by
    have hex : ∀ r : ℕ, ∃ e : ℝ, e ∈ tau '' dyadicIndexSet ∧
        max m₂ (x₂ - ((r : ℝ) + 1)⁻¹) < e ∧ e < x₂ := fun r ↦
      dense_tau_dyadicIndexSet (max m₂ (x₂ - ((r : ℝ) + 1)⁻¹)) x₂
        (le_max_of_le_left hm₂_mem.1.le)
        (max_lt hm₂x₂ (by linarith [show (0 : ℝ) < ((r : ℝ) + 1)⁻¹ by positivity])) hx₂.2
    choose e he_dyad he_gt he_lt using hex
    have hlo : Tendsto (fun r : ℕ ↦ x₂ - ((r : ℝ) + 1)⁻¹) atTop (𝓝 x₂) := by
      simpa using tendsto_const_nhds (x := x₂) |>.sub
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun r : ℕ ↦ (1 : ℝ) / (r + 1)) atTop (𝓝 0))
    have he_tend : Tendsto e atTop (𝓝[Set.Ioc (0 : ℝ) 1] x₂) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hlo.squeeze' tendsto_const_nhds
          (Eventually.of_forall fun r ↦ (le_max_right m₂ (x₂ - ((r : ℝ) + 1)⁻¹)).trans (he_gt r).le)
          (Eventually.of_forall fun r ↦ (he_lt r).le),
        Eventually.of_forall fun r ↦ ⟨hm₂_mem.1.trans_le ((le_max_left _ _).trans (he_gt r).le),
          (he_lt r).le.trans hx₂.2⟩⟩
    exact ge_of_tendsto ((continuousOn_contDeformFn n x₂ hx₂).tendsto.comp he_tend)
      (Eventually.of_forall fun r ↦
        (strictMonoOn_contDeformFn_dyadic hn hm₂_d (he_dyad r)
          ((le_max_left _ _).trans_lt (he_gt r))).le)
  linarith

end ContinuousPart

/-! ### Section 2: Bounded Variation and Function Decomposition (Theorem 1.2) -/

section DecompositionTheorem

/-- $G_n$ has bounded variation on $(0, 1]$ (Theorem 1.2). -/
theorem boundedVariationOn_contDeformFn (n : ℕ) :
    BoundedVariationOn (contDeformFn n) (Set.Ioc (0 : ℝ) 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (monotoneOn_const (c := (1 : ℝ))).congr (fun x _ ↦ (contDeformFn_zero x).symm)
      |>.boundedVariationOn (C := 1) fun x _ ↦ by rw [contDeformFn_zero]; norm_num
  · refine (strictMonoOn_contDeformFn hn).monotoneOn.boundedVariationOn
      (C := eFn n 1 + ∑' y : ℝ, jumpWeight n y) fun x _ ↦ ?_
    rw [abs_of_pos (zero_lt_one.trans (one_lt_contDeformFn hn x)), contDeformFn_def]
    exact add_le_add (deformFn_mem_Ioc hn x).2 (jumpFn_le_tsum_jumpWeight n x)

private lemma boundedVariationOn_sub {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun x ↦ f x - g x) s := by
  have hle : eVariationOn (fun x ↦ f x - g x) s ≤ eVariationOn f s + eVariationOn g s := by
    refine iSup_le fun ⟨N, u, hum, hus⟩ ↦ ?_
    calc ∑ i ∈ Finset.range N, edist (f (u (i + 1)) - g (u (i + 1))) (f (u i) - g (u i))
        ≤ ∑ i ∈ Finset.range N, (edist (f (u (i + 1))) (f (u i)) +
            edist (g (u (i + 1))) (g (u i))) := Finset.sum_le_sum fun i _ ↦ by
          rw [edist_dist, Real.dist_eq, edist_dist, Real.dist_eq, edist_dist, Real.dist_eq,
            show f (u (i + 1)) - g (u (i + 1)) - (f (u i) - g (u i)) =
              (f (u (i + 1)) - f (u i)) - (g (u (i + 1)) - g (u i)) by ring]
          exact (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ENNReal.ofReal_add_le
      _ = (∑ i ∈ Finset.range N, edist (f (u (i + 1))) (f (u i))) +
            (∑ i ∈ Finset.range N, edist (g (u (i + 1))) (g (u i))) := Finset.sum_add_distrib
      _ ≤ eVariationOn f s + eVariationOn g s :=
          add_le_add (eVariationOn.sum_le hum hus) (eVariationOn.sum_le hum hus)
  exact lt_top_iff_ne_top.mp (hle.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hf,
    lt_top_iff_ne_top.mpr hg⟩))

/-- **Theorem 1.2 (bounded variation)**: $F_n$ has bounded variation on $(0, 1]$. -/
theorem boundedVariationOn_deformFn (n : ℕ) :
    BoundedVariationOn (deformFn n) (Set.Ioc (0 : ℝ) 1) := by
  simpa only [show deformFn n = fun x ↦ contDeformFn n x - jumpFn n x from
    funext (deformFn_eq_sub n)] using
    boundedVariationOn_sub (boundedVariationOn_contDeformFn n) (boundedVariationOn_jumpFn n)

/-- **Theorem 1.2 (packaged decomposition)**: for $n \ge 1$, $F_n = G_n - H_n$ has
bounded variation on $(0, 1]$, where $G_n : (0, 1] \to (1, +\infty)$ is continuous and strictly
increasing, $H_n : (0, 1] \to (0, +\infty)$ is strictly increasing, continuous on
$(0, 1] \setminus \tau(\widehat{\mathcal{T}}^R)$, discontinuous on $\tau(\widehat{\mathcal{T}}^R)$,
and $\mathrm{Im}(H_n)$ is bi-Lipschitz equivalent to
$C_{\frac{1}{n+2}} \setminus C_{\frac{1}{n+2}}^b$ with
$\dim_{\mathrm{H}} \mathrm{Im}(H_n) = \frac{\log 2}{\log(n+2)}$. -/
theorem rationalDeformFn_decomposition {n : ℕ} (hn : 1 ≤ n) :
    BoundedVariationOn (deformFn n) (Set.Ioc (0 : ℝ) 1) ∧
      (∀ x : ℝ, deformFn n x = contDeformFn n x - jumpFn n x) ∧
      Set.MapsTo (contDeformFn n) (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) ∧
      Set.MapsTo (jumpFn n) (Set.Ioc (0 : ℝ) 1) (Set.Ioi 0) ∧
      StrictMonoOn (contDeformFn n) (Set.Ioc (0 : ℝ) 1) ∧
      StrictMonoOn (jumpFn n) (Set.Ioc (0 : ℝ) 1) ∧
      ContinuousOn (contDeformFn n) (Set.Ioc (0 : ℝ) 1) ∧
      (∀ x ∈ tau '' dyadicIndexSet, ¬ ContinuousWithinAt (jumpFn n) (Set.Ioc (0 : ℝ) 1) x) ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) 1 \ tau '' dyadicIndexSet,
        ContinuousWithinAt (jumpFn n) (Set.Ioc (0 : ℝ) 1) x) ∧
      (BiLipschitzOnWith
          (Real.toNNReal (((n : ℝ) + 2) / ((n : ℝ) / ((n : ℝ) + 1))))
          (Real.toNNReal (((6 * (n : ℝ) + 4) * Real.exp (((n : ℝ) + 2) * (n : ℝ))) / (n : ℝ)))
          (cantorToJumpFn n) (cantorSetGen (n + 2) \ cantorSetGenFinite (n + 2)) ∧
        Set.BijOn (cantorToJumpFn n) (cantorSetGen (n + 2) \ cantorSetGenFinite (n + 2))
          (jumpFn n '' Set.Ioc (0 : ℝ) 1)) ∧
      dimH (jumpFn n '' Set.Ioc (0 : ℝ) 1) =
        ENNReal.ofReal (Real.log 2 / Real.log ((n : ℝ) + 2)) :=
  ⟨boundedVariationOn_deformFn n, deformFn_eq_sub n, mapsTo_contDeformFn_Ioi_one hn,
    fun _ hx ↦ jumpFn_pos_of_mem_Ioi hn hx.1, strictMonoOn_contDeformFn hn,
    jumpFn_strictMonoOn hn, continuousOn_contDeformFn n,
    fun _ hx ↦ not_continuousWithinAt_jumpFn_of_mem_dyadic hn hx,
    fun _ hx ↦ continuousWithinAt_jumpFn_of_notMem_dyadic n hx,
    ⟨biLipschitzOnWith_cantorToJumpFn hn, bijOn_cantorToJumpFn hn⟩, dimH_image_jumpFn hn⟩

end DecompositionTheorem

/-! ### Section 3: Main Image, Order, and Dimension Theorem (Theorem 1.1) -/

section MainTheoremRat

private lemma deformFn_preimage_eq_of_mem_Ioo {n : ℕ} {a b y₀ : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b ≤ 1) (ha_lt : deformFn n a < y₀)
    (hy₀_lt : y₀ < deformFn n b) :
    ∃ x₀ ∈ Set.Ioo a b, deformFn n x₀ = y₀ := by
  let A : Set ℝ := {x ∈ Set.Ioc a b | y₀ < deformFn n x}
  have hA_ne : A.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hy₀_lt⟩
  have hA_bdd : BddBelow A := ⟨a, fun _ hx ↦ hx.1.1.le⟩
  let x₀ := sInf A
  have ha_le_x₀ : a ≤ x₀ := le_csInf hA_ne fun _ hx ↦ hx.1.1.le
  have hx₀_le_b : x₀ ≤ b := csInf_le hA_bdd ⟨⟨hab, le_rfl⟩, hy₀_lt⟩
  have hx₀_mem_Ioc : x₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨ha0.trans_le ha_le_x₀, hx₀_le_b.trans hb1⟩
  have hx₀_lt_b : x₀ < b := by
    by_contra hge
    have hx₀_eq : x₀ = b := le_antisymm hx₀_le_b (le_of_not_gt hge)
    have hle_ab : ∀ x ∈ Set.Ioo a b, deformFn n x ≤ y₀ := fun x hx ↦ by
      by_contra hgt
      have hxb : x < x₀ := by rw [hx₀_eq]; exact hx.2
      exact absurd (csInf_le hA_bdd ⟨⟨hx.1, hx.2.le⟩, not_le.mp hgt⟩) (not_le_of_gt hxb)
    have hcont_left := continuousWithinAt_deformFn_Iio_of_mem_Ioc n ⟨ha0.trans hab, hb1⟩
    have hle_b := le_of_tendsto hcont_left
      (Filter.mem_of_superset (Ioo_mem_nhdsLT hab) fun _ hx ↦ hle_ab _ hx)
    linarith
  have hx₀_le_y₀ : deformFn n x₀ ≤ y₀ := by
    by_cases hxa : a = x₀
    · rw [← hxa]; exact ha_lt.le
    · have ha_lt_x₀ : a < x₀ := lt_of_le_of_ne ha_le_x₀ hxa
      have hle_left : ∀ x ∈ Set.Ioo a x₀, deformFn n x ≤ y₀ := fun x hx ↦ by
        by_contra hgt
        exact absurd (csInf_le hA_bdd ⟨⟨hx.1, hx.2.le.trans hx₀_le_b⟩, not_le.mp hgt⟩)
          (not_le_of_gt hx.2)
      have hcont_left := continuousWithinAt_deformFn_Iio_of_mem_Ioc n hx₀_mem_Ioc
      exact le_of_tendsto hcont_left
        (Filter.mem_of_superset (Ioo_mem_nhdsLT ha_lt_x₀) fun _ hx ↦ hle_left _ hx)
  have hx₀_eq_y₀ : deformFn n x₀ = y₀ := by
    by_contra hne
    have hlt_y₀ : deformFn n x₀ < y₀ := lt_of_le_of_ne hx₀_le_y₀ hne
    have hG_lt : contDeformFn n x₀ < y₀ + jumpFn n x₀ := by rw [contDeformFn_def]; linarith
    have hcontG_r : ContinuousWithinAt (contDeformFn n) (Set.Ioi x₀) x₀ :=
      (continuousOn_contDeformFn n x₀ hx₀_mem_Ioc).mono_left
        (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hx₀_lt_b)
          fun _ hx ↦ ⟨hx₀_mem_Ioc.1.trans hx.1, hx.2.le.trans hb1⟩))
    obtain ⟨δ, hδ, hδ_prop⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
        (hcontG_r.eventually (Iio_mem_nhds hG_lt)))
    obtain ⟨z, hzA, hz_lt⟩ := exists_lt_of_csInf_lt hA_ne (lt_add_of_pos_right x₀ hδ)
    have hxz_le : x₀ ≤ z := csInf_le hA_bdd hzA
    have hxz_lt : x₀ < z := lt_of_le_of_ne hxz_le (fun heq ↦ by
      have := hzA.2; rw [← heq] at this; linarith)
    have hz_dist : dist z x₀ < δ := by
      rwa [Real.dist_eq, abs_of_pos (sub_pos.mpr hxz_lt), sub_lt_iff_lt_add']
    have hGz := hδ_prop hz_dist hxz_lt
    have hHz := jumpFn_monotone n hxz_lt.le
    have hFz : deformFn n z < y₀ := by rw [deformFn_eq_sub]; linarith
    exact absurd hzA.2 (not_lt_of_ge hFz.le)
  have ha_lt_x₀ : a < x₀ := lt_of_le_of_ne ha_le_x₀ (fun heq ↦ by
    rw [← heq] at hx₀_eq_y₀; linarith)
  exact ⟨x₀, ⟨ha_lt_x₀, hx₀_lt_b⟩, hx₀_eq_y₀⟩

/-- **Theorem 1.1(i)**: for $n \ge 1$,
$\eta_n(\widehat{\mathcal{T}} \setminus \widehat{\mathcal{T}}^R) = (1, e_n(1)]$. -/
theorem eta_image_sdiff_dyadicIndexSet {n : ℕ} (hn : 1 ≤ n) :
    eta n '' (infIndexSet \ dyadicIndexSet) = Set.Ioc 1 (eFn n 1) := by
  ext y₀; constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨one_lt_eta hn hk.1, ?_⟩
    by_cases hk1 : k = constOneSeq
    · rw [hk1, eta_constOneSeq]
    · exact (eta_lt_eFn_one_of_ne hn hk.1 hk1).le
  · rintro ⟨hy1, hy_e⟩
    rcases eq_or_lt_of_le hy_e with rfl | hy_lt
    · exact ⟨constOneSeq, ⟨constOneSeq_mem_infIndexSet, constOneSeq_notMem_dyadicIndexSet⟩,
        eta_constOneSeq n⟩
    · obtain ⟨a, ha_lt, ha_oo⟩ :=
        ((tendsto_deformFn_nhdsWithin_zero n).eventually (Iio_mem_nhds hy1)).and
          (Ioo_mem_nhdsGT zero_lt_one) |>.exists
      have h1_gt : y₀ < deformFn n 1 := by rwa [deformFn_one]
      obtain ⟨x₀, hx₀_oo, hx₀_eq⟩ :=
        deformFn_preimage_eq_of_mem_Ioo ha_oo.1 ha_oo.2 le_rfl ha_lt h1_gt
      let B : Set ℝ := {x ∈ Set.Ioc (0 : ℝ) 1 | deformFn n x = y₀}
      have hB_ne : B.Nonempty := ⟨x₀, ⟨ha_oo.1.trans hx₀_oo.1, hx₀_oo.2.le⟩, hx₀_eq⟩
      have hB_bdd : BddAbove B := ⟨1, fun _ hx ↦ hx.1.2⟩
      let x₁ := sSup B
      have hx₀_le_x₁ : x₀ ≤ x₁ := le_csSup hB_bdd ⟨⟨ha_oo.1.trans hx₀_oo.1, hx₀_oo.2.le⟩, hx₀_eq⟩
      have hx₁_le_one : x₁ ≤ 1 := csSup_le hB_ne fun _ hx ↦ hx.1.2
      have hx₁_mem : x₁ ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨(ha_oo.1.trans hx₀_oo.1).trans_le hx₀_le_x₁, hx₁_le_one⟩
      have hx₁_lt_one : x₁ < 1 := by
        by_contra hge
        have hx₁_eq : x₁ = 1 := le_antisymm hx₁_le_one (le_of_not_gt hge)
        obtain ⟨c, hc_lt, hc_oo⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
          ((continuousWithinAt_deformFn_Iio_one n).eventually (Ioi_mem_nhds h1_gt)))
        obtain ⟨z, hzB, hz_gt⟩ := exists_lt_of_lt_csSup hB_ne
          (show 1 - c < sSup B by change 1 - c < x₁; rw [hx₁_eq]; exact sub_lt_self 1 hc_lt)
        have hz_lt1 : z < 1 := lt_of_le_of_ne hzB.1.2 (fun heq ↦ by
          have := hzB.2; rw [heq, deformFn_one] at this; linarith)
        have hz_dist : dist z 1 < c := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz_lt1)]; linarith
        have := hc_oo hz_dist hz_lt1
        linarith [hzB.2]
      have hx₁_eq : deformFn n x₁ = y₀ := by
        by_cases hx₁B : x₁ ∈ B
        · exact hx₁B.2
        · by_contra hne
          have hcont_left := continuousWithinAt_deformFn_Iio_of_mem_Ioc n hx₁_mem
          obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
            (hcont_left.eventually (isOpen_ne.mem_nhds hne)))
          obtain ⟨z, hzB, hz_gt⟩ := exists_lt_of_lt_csSup hB_ne (sub_lt_self x₁ hδ)
          have hzx₁ : z < x₁ := lt_of_le_of_ne (le_csSup hB_bdd hzB) (fun heq ↦ hx₁B (heq ▸ hzB))
          have hdist : dist z x₁ < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hzx₁)]; linarith
          exact hδ_prop hdist hzx₁ hzB.2
      have hx₁_not_dyad : x₁ ∉ tau '' dyadicIndexSet := by
        intro hx₁_dyad
        have hcontG := (continuousAt_contDeformFn_of_mem_dyadic n hx₁_dyad).continuousWithinAt
          (s := Set.Ioi x₁)
        have htendH := tendsto_jumpFn_nhdsWithin_Ioi n x₁
        have htendF : Tendsto (deformFn n) (𝓝[>] x₁)
            (𝓝 (deformFn n x₁ - jumpWeight n x₁)) := by
          have h := hcontG.tendsto.sub htendH
          rw [show contDeformFn n x₁ - (jumpFn n x₁ + jumpWeight n x₁) =
              deformFn n x₁ - jumpWeight n x₁ from by rw [contDeformFn_def]; ring] at h
          exact h.congr fun x ↦ (deformFn_eq_sub n x).symm
        have hpos_w := jumpWeight_pos hn hx₁_dyad
        obtain ⟨c, hc_lt, hc_oo⟩ :=
          ((htendF.eventually (Iio_mem_nhds
            (by linarith : deformFn n x₁ - jumpWeight n x₁ < y₀))).and
            (Ioo_mem_nhdsGT hx₁_lt_one)).exists
        obtain ⟨x₂, hx₂_oo, hx₂_eq⟩ := deformFn_preimage_eq_of_mem_Ioo
          (hx₁_mem.1.trans hc_oo.1) hc_oo.2 le_rfl hc_lt h1_gt
        have hx₂B : x₂ ∈ B := ⟨⟨(hx₁_mem.1.trans hc_oo.1).trans hx₂_oo.1, hx₂_oo.2.le⟩, hx₂_eq⟩
        exact absurd (le_csSup hB_bdd hx₂B) (not_le_of_gt (hc_oo.1.trans hx₂_oo.1))
      refine ⟨tauInv x₁, ⟨tauInv_mem_infIndexSet x₁, fun hmem ↦ hx₁_not_dyad ?_⟩, ?_⟩
      · exact ⟨tauInv x₁, hmem, tau_tauInv hx₁_mem⟩
      · simpa [deformFn_def] using hx₁_eq

/-- For $n \ge 1$, the full image satisfies $\eta_n(\widehat{\mathcal{T}}) = (1, e_n(1)]$. -/
theorem eta_image_infIndexSet {n : ℕ} (hn : 1 ≤ n) :
    eta n '' infIndexSet = Set.Ioc 1 (eFn n 1) := by
  refine Set.Subset.antisymm (eta_image_infIndexSet_subset_Ioc hn) ?_
  rw [← eta_image_sdiff_dyadicIndexSet hn]
  exact Set.image_mono Set.sdiff_subset

/-- **Theorem 1.1 (packaged main theorem)**: for $n \ge 1$,
(i) $\eta_n(\widehat{\mathcal{T}} \setminus \widehat{\mathcal{T}}^R) = (1, e_n(1)]$,
$\eta_n(\widehat{\mathcal{T}}^R) \subseteq (1, e_n(1))$, and $\eta_n((1, 1, \dots)) = e_n(1)$;
(ii) $\eta_n(k) > \eta_n(l) \iff k \succ l$ on $\widehat{\mathcal{T}}_2$;
(iii) $\dim_{\mathrm{H}} \eta_n(\widehat{\mathcal{T}}_2) = \frac{\log((1+\sqrt{5})/2)}{\log 2}$. -/
theorem rationalDeform_main_theorem {n : ℕ} (hn : 1 ≤ n) :
    eta n '' (infIndexSet \ dyadicIndexSet) = Set.Ioc 1 (eFn n 1) ∧
      eta n '' dyadicIndexSet ⊆ Set.Ioo 1 (eFn n 1) ∧
      eta n constOneSeq = eFn n 1 ∧
      (∀ k ∈ infIndexSetGe 2, ∀ l ∈ infIndexSetGe 2, (eta n l < eta n k ↔ RevLexGt k l)) ∧
      dimH (eta n '' infIndexSetGe 2) =
        ENNReal.ofReal (Real.log ((1 + Real.sqrt 5) / 2) / Real.log 2) :=
  ⟨eta_image_sdiff_dyadicIndexSet hn, eta_image_dyadicIndexSet_subset_Ioo hn, eta_constOneSeq n,
    fun _ hk _ hl ↦ eta_lt_eta_iff_revLexGt_ge_two hn hk hl, dimH_eta_infIndexSetGe_two hn⟩

end MainTheoremRat

end Papers.arxiv_2309_10259.MultipleZeta.RationalDeformation
