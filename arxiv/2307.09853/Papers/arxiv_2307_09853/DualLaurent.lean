module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renrong Mao, Ernest X.W. Xia, "A proof of a
   conjecture of Mao on Beck's partition statistics modulo 8", arXiv:2307.09853,
   https://arxiv.org/abs/2307.09853, DOI: https://doi.org/10.1016/j.jmaa.2023.127837. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_09853/README.md.
-/

public import Papers.arxiv_2307_09853.GeneralizedLambert
public import Mathlib.Algebra.DualNumber

/-!
# Dual-Number Differentiation of `qPochInf` and `qBracketUnit`

Establishes first-order dual-number expansions `(DualNumber K)⸨X⸩` for `LaurentSeries.qPochInf`
and `LaurentSeries.qBracketUnit`, yielding the logarithmic derivative identities used in Chan's
generalized Lambert identity (`\eqref{genchan}`) and its derivative forms.

## Main declarations

* `Papers.arxiv_2307_09853.dualEmb`, `Papers.arxiv_2307_09853.dualFst`,
  `Papers.arxiv_2307_09853.dualSnd`: dual-number Laurent series embeddings and projections.
* `Papers.arxiv_2307_09853.dualSnd_qPochInf_one_add_eps`: dual-number expansion of
  $(c(1+s\varepsilon); q)_\infty$.
* `Papers.arxiv_2307_09853.dual_qBracketUnit_one_add_eps`,
  `Papers.arxiv_2307_09853.dual_qBracketUnit_one_add_eps_at_one`: dual-number expansions
  $[a(1+\varepsilon); q]_\infty = [a; q]_\infty (1 - \varepsilon X(a; q))$ and
  $[1+\varepsilon; q]_\infty = -\varepsilon (q; q)_\infty^2$.

## Source correspondence

`main.tex`: `\eqref{defx}`, `\eqref{genchan}`, and lines 568–583.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_09853

open HahnSeries LaurentSeries
open scoped LaurentSeries

section DualDiff

/-- Coefficientwise dual-number embedding `R⸨X⸩ →+* (DualNumber R)⸨X⸩`. -/
noncomputable def dualEmb (R : Type*) [CommRing R] : R⸨X⸩ →+* (DualNumber R)⸨X⸩ :=
  HahnSeries.mapRingHom (TrivSqZeroExt.inlHom R R)

/-- Coefficientwise first-part projection `(DualNumber R)⸨X⸩ →+* R⸨X⸩`. -/
noncomputable def dualFst (R : Type*) [CommRing R] : (DualNumber R)⸨X⸩ →+* R⸨X⸩ :=
  HahnSeries.mapRingHom (TrivSqZeroExt.fstHom R R R).toRingHom

/-- Coefficientwise second-part (`ε`-component) extraction `(DualNumber R)⸨X⸩ → R⸨X⸩`. -/
def dualSnd {R : Type*} [CommRing R] (f : (DualNumber R)⸨X⸩) : R⸨X⸩ where
  coeff g := (f.coeff g).snd
  isPWO_support' := f.isPWO_support.mono fun g hg ↦ by
    simp only [HahnSeries.mem_support, ne_eq] at hg ⊢
    intro h0; apply hg; exact congrArg TrivSqZeroExt.snd h0

@[simp]
theorem dualSnd_coeff {R : Type*} [CommRing R] (f : (DualNumber R)⸨X⸩) (g : ℤ) :
    (dualSnd f).coeff g = (f.coeff g).snd := rfl

@[simp]
theorem dualEmb_coeff {R : Type*} [CommRing R] (x : R⸨X⸩) (g : ℤ) :
    (dualEmb R x).coeff g = TrivSqZeroExt.inl (x.coeff g) := by
  simp [dualEmb, HahnSeries.coeff_mapRingHom]

@[simp]
theorem dualFst_coeff {R : Type*} [CommRing R] (f : (DualNumber R)⸨X⸩) (g : ℤ) :
    (dualFst R f).coeff g = (f.coeff g).fst := by
  simp [dualFst, HahnSeries.coeff_mapRingHom]

@[simp]
theorem dualSnd_emb {R : Type*} [CommRing R] (x : R⸨X⸩) :
    dualSnd (dualEmb R x) = 0 := by
  ext g; simp

@[simp]
theorem dualFst_emb {R : Type*} [CommRing R] (x : R⸨X⸩) :
    dualFst R (dualEmb R x) = x := by
  ext g; simp

theorem dualSnd_inr_mul_emb {R : Type*} [CommRing R] (s : R) (x : R⸨X⸩) :
    dualSnd (HahnSeries.C (TrivSqZeroExt.inr s : DualNumber R) * dualEmb R x) =
      HahnSeries.C s * x := by
  refine HahnSeries.ext (funext fun g ↦ ?_)
  rw [dualSnd_coeff, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
    dualEmb_coeff, TrivSqZeroExt.inr_mul_inl, TrivSqZeroExt.snd_inr,
    HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, op_smul_eq_mul, smul_eq_mul]

theorem dualSnd_eps_mul_emb {R : Type*} [CommRing R] (x : R⸨X⸩) :
    dualSnd (HahnSeries.C (DualNumber.eps : DualNumber R) * dualEmb R x) = x := by
  change dualSnd (HahnSeries.C (TrivSqZeroExt.inr (1 : R) : DualNumber R) * dualEmb R x) = x
  rw [dualSnd_inr_mul_emb, map_one, one_mul]

theorem dualSnd_add {R : Type*} [CommRing R] (f g : (DualNumber R)⸨X⸩) :
    dualSnd (f + g) = dualSnd f + dualSnd g := by
  ext d; simp

theorem dualSnd_sub {R : Type*} [CommRing R] (f g : (DualNumber R)⸨X⸩) :
    dualSnd (f - g) = dualSnd f - dualSnd g := by
  ext d; simp

theorem dualSnd_neg {R : Type*} [CommRing R] (f : (DualNumber R)⸨X⸩) :
    dualSnd (-f) = -dualSnd f := by
  ext d; simp

theorem dual_decomp {R : Type*} [CommRing R] (f : (DualNumber R)⸨X⸩) :
    f = dualEmb R (dualFst R f) +
      HahnSeries.C (DualNumber.eps : DualNumber R) * dualEmb R (dualSnd f) := by
  refine HahnSeries.ext (funext fun d ↦ ?_)
  rw [HahnSeries.coeff_add, dualEmb_coeff, dualFst_coeff, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul, DualNumber.eps, dualEmb_coeff, dualSnd_coeff]
  apply TrivSqZeroExt.ext <;> simp

theorem dualSnd_mul {R : Type*} [CommRing R] (f g : (DualNumber R)⸨X⸩) :
    dualSnd (f * g) = dualFst R f * dualSnd g + dualSnd f * dualFst R g := by
  have he2 : (HahnSeries.C (DualNumber.eps : DualNumber R) : (DualNumber R)⸨X⸩) ^ 2 = 0 := by
    rw [sq, ← map_mul HahnSeries.C, DualNumber.eps_mul_eps, map_zero]
  have hmul : f * g = dualEmb R (dualFst R f * dualFst R g) +
      HahnSeries.C (DualNumber.eps : DualNumber R) *
        dualEmb R (dualFst R f * dualSnd g + dualSnd f * dualFst R g) := by
    conv_lhs => rw [dual_decomp f, dual_decomp g]
    rw [mul_add, add_mul, add_mul, map_mul, map_add, map_mul, map_mul, mul_add]
    have ha3 : (HahnSeries.C (DualNumber.eps : DualNumber R) * dualEmb R (dualSnd f)) *
        (HahnSeries.C (DualNumber.eps : DualNumber R) * dualEmb R (dualSnd g)) = 0 := by
      calc _ = (HahnSeries.C (DualNumber.eps : DualNumber R) ^ 2) *
            (dualEmb R (dualSnd f) * dualEmb R (dualSnd g)) := by ring
        _ = 0 := by rw [he2, zero_mul]
    rw [ha3, add_zero]; ring
  rw [hmul, dualSnd_add, dualSnd_emb, zero_add, dualSnd_eps_mul_emb]

private lemma dualSnd_qPochhammer {K : Type*} [Field K] (c q : K⸨X⸩)
    (hc : ∀ n : ℕ, c * q ^ n ≠ 1) (N : ℕ) (s : K) :
    let emb := dualEmb K
    let ueps : (DualNumber K)⸨X⸩ := 1 + HahnSeries.C (TrivSqZeroExt.inr s)
    TauCeti.qPochhammer (emb c * ueps) (emb q) N =
      emb (TauCeti.qPochhammer c q N) *
        (1 - HahnSeries.C (TrivSqZeroExt.inr s) *
          emb (∑ k ∈ Finset.range N, c * q ^ k / (1 - c * q ^ k))) := by
  intro emb ueps
  have he2 : (HahnSeries.C (TrivSqZeroExt.inr s : DualNumber K) : (DualNumber K)⸨X⸩) ^ 2 = 0 := by
    rw [sq, ← map_mul HahnSeries.C, TrivSqZeroExt.inr_mul_inr, map_zero]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ih, Finset.sum_range_succ]
    set P := TauCeti.qPochhammer c q N
    set S := ∑ k ∈ Finset.range N, c * q ^ k / (1 - c * q ^ k)
    set t := c * q ^ N
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm (hc N))
    have hfac : 1 - emb c * ueps * (emb q) ^ N =
        emb (1 - t) * (1 - HahnSeries.C (TrivSqZeroExt.inr s) * emb (t / (1 - t))) := by
      have ht_emb : emb (1 - t) * emb (t / (1 - t)) = emb t := by
        rw [← map_mul, mul_div_cancel₀ _ h1t]
      have hu : emb c * ueps * (emb q) ^ N =
          emb t + HahnSeries.C (TrivSqZeroExt.inr s) * emb t := by
        simp only [ueps, t, map_mul, map_pow]; ring
      calc 1 - emb c * ueps * (emb q) ^ N
          = (1 - emb t) - HahnSeries.C (TrivSqZeroExt.inr s) * emb t := by rw [hu]; ring
        _ = emb (1 - t) -
              HahnSeries.C (TrivSqZeroExt.inr s) * (emb (1 - t) * emb (t / (1 - t))) := by
            rw [ht_emb, map_sub, map_one]
        _ = emb (1 - t) * (1 - HahnSeries.C (TrivSqZeroExt.inr s) * emb (t / (1 - t))) := by ring
    rw [hfac, map_mul, map_add emb S (t / (1 - t))]
    calc emb P * (1 - HahnSeries.C (TrivSqZeroExt.inr s) * emb S) *
          (emb (1 - t) * (1 - HahnSeries.C (TrivSqZeroExt.inr s) * emb (t / (1 - t))))
        = emb P * emb (1 - t) *
            (1 - HahnSeries.C (TrivSqZeroExt.inr s) * (emb S + emb (t / (1 - t))) +
              (HahnSeries.C (TrivSqZeroExt.inr s) ^ 2) * (emb S * emb (t / (1 - t)))) := by ring
      _ = emb P * emb (1 - t) *
            (1 - HahnSeries.C (TrivSqZeroExt.inr s) * (emb S + emb (t / (1 - t)))) := by
          rw [he2, zero_mul, add_zero]

/-- Dual-number expansion of `(c (1 + s ε); q)_\infty` in `(DualNumber K)⸨X⸩`. -/
theorem dualSnd_qPochInf_one_add_eps {K : Type*} [Field K] {c q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hc : ∀ n : ℕ, c * q ^ n ≠ 1) (s : K) :
    let emb := dualEmb K
    let ueps : (DualNumber K)⸨X⸩ := 1 + HahnSeries.C (TrivSqZeroExt.inr s)
    qPochInf (emb c * ueps) (emb q) =
      emb (qPochInf c q) *
        (1 - HahnSeries.C (TrivSqZeroExt.inr s) * emb (geomLambertFamily c q).hsum) := by
  intro emb ueps
  have hq_emb : 0 < (emb q).orderTop := by
    dsimp [emb, dualEmb]; rw [HahnSeries.mapRingHom_apply]
    rwa [orderTop_map_of_injective q TrivSqZeroExt.inl_injective]
  have hfst : dualFst K (qPochInf (emb c * ueps) (emb q)) = qPochInf c q := by
    let fstHom : DualNumber K →+* K := (TrivSqZeroExt.fstHom K K K : DualNumber K →+* K)
    have hfst_q : dualFst K (emb q) = q := dualFst_emb q
    have hqp : 0 < ((emb q).map fstHom).orderTop := by
      rw [← HahnSeries.mapRingHom_apply]; change 0 < (dualFst K (emb q)).orderTop; rwa [hfst_q]
    change HahnSeries.mapRingHom fstHom (qPochInf (emb c * ueps) (emb q)) = _
    rw [HahnSeries.mapRingHom_apply, map_qPochInf fstHom (emb c * ueps) hq_emb hqp,
      ← HahnSeries.mapRingHom_apply, ← HahnSeries.mapRingHom_apply]
    have hfst_c : dualFst K (emb c * ueps) = c := by
      rw [map_mul, dualFst_emb]
      have h2 : dualFst K ueps = 1 := by
        refine HahnSeries.ext (funext fun d ↦ ?_)
        rw [dualFst_coeff, HahnSeries.coeff_add, HahnSeries.coeff_one, HahnSeries.coeff_one,
          HahnSeries.C_apply, HahnSeries.coeff_single, TrivSqZeroExt.fst_add]
        split_ifs <;> simp only [TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_zero,
          TrivSqZeroExt.fst_inr, add_zero]
      rw [h2, mul_one]
    change qPochInf (dualFst K (emb c * ueps)) (dualFst K (emb q)) = _
    rw [hfst_c, hfst_q]
  have hsnd : dualSnd (qPochInf (emb c * ueps) (emb q)) =
      -(HahnSeries.C s * (qPochInf c q * (geomLambertFamily c q).hsum)) := by
    ext d
    by_cases hq0 : q = 0
    · subst hq0
      have hqs : emb (0 : K⸨X⸩) = 0 := map_zero emb
      rw [hqs, qPochInf_zero_right, qPochInf_zero_right]
      have hsum0 : (geomLambertFamily c 0).hsum = c / (1 - c) := by
        ext g; rw [HahnSeries.SummableFamily.coeff_hsum, finsum_eq_single _ 0]
        · simp [geomLambertFamily_apply _ hq]
        · intro n hn; simp [geomLambertFamily_apply _ hq, zero_pow hn]
      rw [hsum0]
      have hc0 := hc 0; rw [pow_zero, mul_one] at hc0
      have h1c : 1 - c ≠ 0 := sub_ne_zero.mpr hc0.symm
      have hrw : 1 - emb c * ueps =
          emb (1 - c) * (1 - HahnSeries.C (TrivSqZeroExt.inr s) * emb (c / (1 - c))) := by
        have ht : emb (1 - c) * emb (c / (1 - c)) = emb c := by
          rw [← map_mul, mul_div_cancel₀ _ h1c]
        have hu : emb c * ueps = emb c + HahnSeries.C (TrivSqZeroExt.inr s) * emb c := by
          simp only [ueps]; ring
        calc 1 - emb c * ueps
            = (1 - emb c) - HahnSeries.C (TrivSqZeroExt.inr s) * emb c := by rw [hu]; ring
          _ = emb (1 - c) -
                HahnSeries.C (TrivSqZeroExt.inr s) * (emb (1 - c) * emb (c / (1 - c))) := by
              rw [ht, map_sub, map_one]
          _ = emb (1 - c) * (1 - HahnSeries.C (TrivSqZeroExt.inr s) * emb (c / (1 - c))) := by ring
      have hex : emb (1 - c) * (1 - HahnSeries.C (TrivSqZeroExt.inr s) * emb (c / (1 - c))) =
          emb (1 - c) + HahnSeries.C (TrivSqZeroExt.inr s) *
            emb (-((1 - c) * (c / (1 - c)))) := by
        simp only [map_neg, map_mul]; ring
      rw [hrw, hex, dualSnd_add, dualSnd_emb, zero_add, dualSnd_inr_mul_emb, mul_div_cancel₀ _ h1c]
      simp [mul_comm]
    set Lp := (qPochInf c q).order
    have hP0 : qPochInf c q ≠ 0 := (qPochInf_ne_zero_iff hq).mpr hc
    have hLp : (Lp : WithTop ℤ) = (qPochInf c q).orderTop := order_eq_orderTop_of_ne_zero hP0
    have hord_geom : ∃ Lg : ℤ, ∀ n : ℕ, (Lg : WithTop ℤ) ≤ (geomLambertFamily c q n).orderTop := by
      have hfin := finite_lambert_geom_neg c q hq 0
      set S0 := hfin.toFinset.image (fun n ↦ (geomLambertFamily c q n).order)
      set Lg : ℤ := if hne : S0.Nonempty then S0.min' hne - 1 else 0
      refine ⟨min 0 Lg, fun n ↦ ?_⟩
      by_cases hn : n ∈ hfin.toFinset
      · by_cases hgn : geomLambertFamily c q n = 0
        · rw [hgn, orderTop_zero]; exact le_top
        · rw [← order_eq_orderTop_of_ne_zero hgn, WithTop.coe_le_coe]
          have hmem : (geomLambertFamily c q n).order ∈ S0 := Finset.mem_image_of_mem _ hn
          have hne : S0.Nonempty := ⟨_, hmem⟩
          have hmin : S0.min' hne ≤ (geomLambertFamily c q n).order := Finset.min'_le _ _ hmem
          have hLg_eq : Lg = S0.min' hne - 1 := by simp only [Lg, dite_eq_left hne]
          have hLg_le : Lg ≤ (geomLambertFamily c q n).order := by omega
          exact le_trans (min_le_right 0 Lg) hLg_le
      · have h0 := hfin.mem_toFinset.not.mp hn
        simp only [Set.mem_ofPred_eq, not_not] at h0
        exact le_trans (WithTop.coe_le_coe.mpr (min_le_left 0 Lg)) (by
          rw [geomLambertFamily_apply _ hq]; exact h0)
    obtain ⟨Lg, hLg⟩ := hord_geom
    obtain ⟨B₁, hB₁⟩ := orderTop_sub_prod_range_qPochInf (emb c * ueps) hq_emb (d + 1)
    obtain ⟨B₂, hB₂⟩ := orderTop_sub_prod_range_qPochInf c hq (d + 1 - Lg)
    have hfin_geom := finite_lambert_geom_neg c q hq (d + 1 - Lp)
    set B₃ : ℕ := if hne : hfin_geom.toFinset.Nonempty then hfin_geom.toFinset.max' hne + 1 else 0
    set M : ℕ := max B₁ (max B₂ B₃)
    have h1 := coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (lt_add_one d)).trans_le (hB₁ M (le_max_left _ _)))
    rw [HahnSeries.coeff_sub, sub_eq_zero] at h1
    have h1snd := congrArg TrivSqZeroExt.snd h1
    rw [← dualSnd_coeff, ← dualSnd_coeff] at h1snd
    rw [h1snd, dualSnd_qPochhammer c q hc M s]
    have htrunc : dualSnd (emb (TauCeti.qPochhammer c q M) *
        (1 - HahnSeries.C (TrivSqZeroExt.inr s) *
          emb (∑ k ∈ Finset.range M, c * q ^ k / (1 - c * q ^ k)))) =
        -(HahnSeries.C s * (TauCeti.qPochhammer c q M *
          ∑ k ∈ Finset.range M, c * q ^ k / (1 - c * q ^ k))) := by
      have hex : emb (TauCeti.qPochhammer c q M) * (1 - HahnSeries.C (TrivSqZeroExt.inr s) *
          emb (∑ k ∈ Finset.range M, c * q ^ k / (1 - c * q ^ k))) =
          emb (TauCeti.qPochhammer c q M) + HahnSeries.C (TrivSqZeroExt.inr s) *
            emb (-(TauCeti.qPochhammer c q M *
              ∑ k ∈ Finset.range M, c * q ^ k / (1 - c * q ^ k))) := by
        simp only [map_neg, map_mul]; ring
      rw [hex, dualSnd_add, dualSnd_emb, zero_add, dualSnd_inr_mul_emb,
        HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul, smul_neg]
    rw [htrunc]
    have hdiff1 : ((d + 1 : ℤ) : WithTop ℤ) ≤
        ((qPochInf c q - TauCeti.qPochhammer c q M) * (geomLambertFamily c q).hsum).orderTop := by
      have hsum_ge : (Lg : WithTop ℤ) ≤ (geomLambertFamily c q).hsum.orderTop := by
        rw [le_orderTop_iff_forall]; intro g hg
        rw [HahnSeries.SummableFamily.coeff_hsum]
        exact finsum_eq_zero_of_forall_eq_zero fun n ↦
          coeff_eq_zero_of_lt_orderTop (hg.trans_le (hLg n))
      calc ((d + 1 : ℤ) : WithTop ℤ) = ((d + 1 - Lg : ℤ) : WithTop ℤ) + (Lg : WithTop ℤ) := by
            rw [← WithTop.coe_add]; congr 1; ring
        _ ≤ (qPochInf c q - TauCeti.qPochhammer c q M).orderTop +
              (geomLambertFamily c q).hsum.orderTop :=
            add_le_add (hB₂ M ((le_max_left _ _).trans (le_max_right _ _))) hsum_ge
        _ ≤ _ := orderTop_add_le_mul
    have hdiff2 : ((d + 1 : ℤ) : WithTop ℤ) ≤
        (qPochInf c q * ((geomLambertFamily c q).hsum -
          ∑ k ∈ Finset.range M, c * q ^ k / (1 - c * q ^ k))).orderTop := by
      have htail_ge : ((d + 1 - Lp : ℤ) : WithTop ℤ) ≤
          ((geomLambertFamily c q).hsum -
            ∑ k ∈ Finset.range M, c * q ^ k / (1 - c * q ^ k)).orderTop := by
        rw [le_orderTop_iff_forall]; intro g hg
        have hg_lt : g < d + 1 - Lp := WithTop.coe_lt_coe.mp hg
        have hsum_eq : (∑ k ∈ Finset.range M, c * q ^ k / (1 - c * q ^ k)).coeff g =
            ∑ k ∈ Finset.range M, ((geomLambertFamily c q k).coeff g) := by
          rw [HahnSeries.coeff_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [geomLambertFamily_apply _ hq]
        rw [HahnSeries.coeff_sub, HahnSeries.SummableFamily.coeff_hsum, hsum_eq, sub_eq_zero]
        refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
        simp only [Function.mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hn ⊢
        by_contra hge
        have hn_not : n ∉ hfin_geom.toFinset := fun hmem ↦ by
          have hne : hfin_geom.toFinset.Nonempty := ⟨n, hmem⟩
          have hm : n ≤ hfin_geom.toFinset.max' hne := Finset.le_max' _ _ hmem
          have hB3_eq : B₃ = hfin_geom.toFinset.max' hne + 1 := by simp only [B₃, dite_eq_left hne]
          have hle : B₃ ≤ n := (le_max_right _ _).trans (le_max_right _ _) |>.trans
            (Nat.le_of_not_lt hge)
          omega
        have h0 := hfin_geom.mem_toFinset.not.mp hn_not
        simp only [Set.mem_ofPred_eq, not_not] at h0
        exact hn (coeff_eq_zero_of_lt_orderTop
          ((WithTop.coe_lt_coe.mpr hg_lt).trans_le (by rwa [geomLambertFamily_apply _ hq])))
      calc ((d + 1 : ℤ) : WithTop ℤ) = (Lp : WithTop ℤ) + ((d + 1 - Lp : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; congr 1; ring
        _ ≤ (qPochInf c q).orderTop + _ := add_le_add hLp.le htail_ge
        _ ≤ _ := orderTop_add_le_mul
    have hP_diff : ((qPochInf c q * (geomLambertFamily c q).hsum -
        TauCeti.qPochhammer c q M * ∑ k ∈ Finset.range M, c * q ^ k / (1 - c * q ^ k))).orderTop ≥
        ((d + 1 : ℤ) : WithTop ℤ) := by
      rw [show qPochInf c q * (geomLambertFamily c q).hsum -
          TauCeti.qPochhammer c q M * ∑ k ∈ Finset.range M, c * q ^ k / (1 - c * q ^ k) =
        (qPochInf c q - TauCeti.qPochhammer c q M) * (geomLambertFamily c q).hsum +
          qPochInf c q * ((geomLambertFamily c q).hsum -
            ∑ k ∈ Finset.range M, c * q ^ k / (1 - c * q ^ k)) -
          (qPochInf c q - TauCeti.qPochhammer c q M) *
            ((geomLambertFamily c q).hsum -
              ∑ k ∈ Finset.range M, c * q ^ k / (1 - c * q ^ k)) by ring]
      have htot : ((d + 1 : ℤ) : WithTop ℤ) ≤
          ((qPochInf c q - TauCeti.qPochhammer c q M) * ((geomLambertFamily c q).hsum -
            ∑ k ∈ Finset.range M, c * q ^ k / (1 - c * q ^ k))).orderTop := by
        have htail_g : (Lg : WithTop ℤ) ≤ ((geomLambertFamily c q).hsum -
            ∑ k ∈ Finset.range M, c * q ^ k / (1 - c * q ^ k)).orderTop := by
          rw [le_orderTop_iff_forall]; intro g hg
          rw [HahnSeries.coeff_sub]
          have hc1 : ((geomLambertFamily c q).hsum).coeff g = 0 := by
            rw [HahnSeries.SummableFamily.coeff_hsum]
            exact finsum_eq_zero_of_forall_eq_zero fun n ↦
              coeff_eq_zero_of_lt_orderTop (hg.trans_le (hLg n))
          have hc2 : (∑ k ∈ Finset.range M, (geomLambertFamily c q k).coeff g) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ coeff_eq_zero_of_lt_orderTop (hg.trans_le (hLg k))
          have hceq : (∑ k ∈ Finset.range M, c * q ^ k / (1 - c * q ^ k)).coeff g =
              ∑ k ∈ Finset.range M, (geomLambertFamily c q k).coeff g := by
            rw [HahnSeries.coeff_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [geomLambertFamily_apply _ hq]
          rw [hc1, hceq, hc2, sub_self]
        calc ((d + 1 : ℤ) : WithTop ℤ) = ((d + 1 - Lg : ℤ) : WithTop ℤ) + (Lg : WithTop ℤ) := by
              rw [← WithTop.coe_add]; congr 1; ring
          _ ≤ _ := (add_le_add (hB₂ M ((le_max_left _ _).trans (le_max_right _ _))) htail_g).trans
              orderTop_add_le_mul
      have h12 : ((d + 1 : ℤ) : WithTop ℤ) ≤
          ((qPochInf c q - TauCeti.qPochhammer c q M) * (geomLambertFamily c q).hsum +
            qPochInf c q * ((geomLambertFamily c q).hsum -
              ∑ k ∈ Finset.range M, c * q ^ k / (1 - c * q ^ k))).orderTop :=
        le_trans (le_min hdiff1 hdiff2) min_orderTop_le_orderTop_add
      rw [sub_eq_add_neg]
      exact le_trans (le_min h12 (by rwa [orderTop_neg])) min_orderTop_le_orderTop_add
    have hc_eq := coeff_eq_zero_of_lt_orderTop
      ((WithTop.coe_lt_coe.mpr (lt_add_one d)).trans_le hP_diff)
    rw [HahnSeries.coeff_sub, sub_eq_zero] at hc_eq
    simp only [HahnSeries.coeff_neg, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      hc_eq]
  rw [dual_decomp (qPochInf (emb c * ueps) (emb q)), hfst, hsnd]
  have hsmul : HahnSeries.C (DualNumber.eps : DualNumber K) *
      emb (-(HahnSeries.C s * (qPochInf c q * (geomLambertFamily c q).hsum))) =
      -(HahnSeries.C (TrivSqZeroExt.inr s) *
        (emb (qPochInf c q) * emb (geomLambertFamily c q).hsum)) := by
    have hCs : HahnSeries.C (DualNumber.eps : DualNumber K) * emb (HahnSeries.C s) =
        HahnSeries.C (TrivSqZeroExt.inr s : DualNumber K) := by
      have hemb : emb (HahnSeries.C s) =
          HahnSeries.C (TrivSqZeroExt.inl s : DualNumber K) := by
        refine HahnSeries.ext (funext fun g ↦ ?_)
        rw [dualEmb_coeff, HahnSeries.C_apply, HahnSeries.C_apply, HahnSeries.coeff_single,
          HahnSeries.coeff_single]
        split_ifs
        · rfl
        · exact (map_zero (TrivSqZeroExt.inlHom K K)).symm
      rw [hemb, ← map_mul HahnSeries.C]
      congr 1; apply TrivSqZeroExt.ext
      · simp only [DualNumber.eps, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inr,
          TrivSqZeroExt.fst_inl, zero_mul]
      · simp only [DualNumber.eps, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inr,
          TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
          op_smul_eq_mul, smul_zero, one_mul, zero_add]
    calc _ = -(HahnSeries.C (DualNumber.eps : DualNumber K) * emb (HahnSeries.C s) *
            (emb (qPochInf c q) * emb (geomLambertFamily c q).hsum)) := by
          simp only [map_neg, map_mul]; ring
      _ = _ := by rw [hCs]
  rw [hsmul]; ring

/-- Dual-number expansion of `[a(1 + ε); q]_\infty` for `a ∉ q^ℤ`. -/
theorem dual_qBracketUnit_one_add_eps {K : Type*} [Field K] {a q : K⸨X⸩}
    (hq : 0 < q.orderTop) (ha : a ≠ 0) (haq : ∀ n : ℤ, a ≠ q ^ n) :
    let emb := dualEmb K
    let ueps : ((DualNumber K)⸨X⸩)ˣ :=
      ⟨1 + HahnSeries.C DualNumber.eps, 1 - HahnSeries.C DualNumber.eps, by
        have he2 : (HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) ^ 2 = 0 := by
          rw [sq, ← map_mul HahnSeries.C, DualNumber.eps_mul_eps, map_zero]
        linear_combination -he2, by
        have he2 : (HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) ^ 2 = 0 := by
          rw [sq, ← map_mul HahnSeries.C, DualNumber.eps_mul_eps, map_zero]
        linear_combination -he2⟩
    let ua : ((DualNumber K)⸨X⸩)ˣ := Units.map emb.toMonoidHom (Units.mk0 a ha)
    qBracketUnit (ua * ueps) (emb q) =
      emb (qBracket a q) * (1 - HahnSeries.C DualNumber.eps * emb (Xlam a q)) := by
  intro emb ueps ua
  have he2 : (HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) ^ 2 = 0 := by
    rw [sq, ← map_mul HahnSeries.C, DualNumber.eps_mul_eps, map_zero]
  have hc1 : ∀ n : ℕ, a * q ^ n ≠ 1 := fun n hn ↦ haq (-(n : ℤ)) (by
    rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left hn)
  have hc2 : ∀ n : ℕ, (q / a) * q ^ n ≠ 1 := fun n hn ↦ haq ((n + 1 : ℕ) : ℤ) (by
    rw [zpow_natCast]
    have hqpow : q / a * q ^ n = q ^ (n + 1) / a := by rw [pow_succ]; ring
    rw [hqpow] at hn; exact ((div_eq_one_iff_eq ha).mp hn).symm)
  have hp1 := dualSnd_qPochInf_one_add_eps hq hc1 (1 : K)
  have hp2 := dualSnd_qPochInf_one_add_eps hq hc2 (-1 : K)
  rw [qBracketUnit_def, qBracket_def]
  have hinv_ua : ((ua * ueps)⁻¹ : ((DualNumber K)⸨X⸩)ˣ) = ua⁻¹ * ueps⁻¹ := by
    rw [mul_inv_rev, mul_comm]
  have hua_val : (ua : (DualNumber K)⸨X⸩) = emb a := by
    simp [ua]
  have hua_inv : (↑ua⁻¹ : (DualNumber K)⸨X⸩) = emb a⁻¹ := by
    change ↑(Units.map emb.toMonoidHom (Units.mk0 a ha))⁻¹ = emb a⁻¹
    rw [← map_inv, Units.coe_map]
    simp
  have hueps_val : (ueps : (DualNumber K)⸨X⸩) = 1 + HahnSeries.C (TrivSqZeroExt.inr (1 : K)) :=
    rfl
  have hueps_inv : (↑ueps⁻¹ : (DualNumber K)⸨X⸩) =
      1 + HahnSeries.C (TrivSqZeroExt.inr (-1 : K)) := by
    change 1 - HahnSeries.C (TrivSqZeroExt.inr (1 : K)) = _
    rw [sub_eq_add_neg, ← map_neg HahnSeries.C, ← TrivSqZeroExt.inr_neg]
  rw [Units.val_mul, hua_val, hueps_val, hp1, hinv_ua, Units.val_mul, hua_inv, hueps_inv,
    show emb q * (emb a⁻¹ * (1 + HahnSeries.C (TrivSqZeroExt.inr (-1 : K)))) =
      emb (q / a) * (1 + HahnSeries.C (TrivSqZeroExt.inr (-1 : K))) by
      rw [← mul_assoc, ← map_mul, div_eq_mul_inv], hp2]
  have heps1 : HahnSeries.C (TrivSqZeroExt.inr (1 : K)) =
      (HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) := rfl
  have heps_neg1 : HahnSeries.C (TrivSqZeroExt.inr (-1 : K)) =
      -(HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) := by
    rw [TrivSqZeroExt.inr_neg, map_neg]; rfl
  rw [heps1, heps_neg1, Xlam_eq_sub_geom hq ha, map_mul, map_sub]
  calc (emb (qPochInf a q) * (1 - HahnSeries.C DualNumber.eps * emb (geomLambertFamily a q).hsum)) *
      (emb (qPochInf (q / a) q) *
        (1 - -HahnSeries.C DualNumber.eps * emb (geomLambertFamily (q / a) q).hsum))
      = (emb (qPochInf a q) * emb (qPochInf (q / a) q)) *
          (1 - HahnSeries.C DualNumber.eps *
            (emb (geomLambertFamily a q).hsum - emb (geomLambertFamily (q / a) q).hsum) -
            (HahnSeries.C DualNumber.eps ^ 2) *
              (emb (geomLambertFamily a q).hsum *
                emb (geomLambertFamily (q / a) q).hsum)) := by ring
    _ = emb (qPochInf a q) * emb (qPochInf (q / a) q) *
          (1 - HahnSeries.C DualNumber.eps *
            (emb (geomLambertFamily a q).hsum - emb (geomLambertFamily (q / a) q).hsum)) := by
        rw [he2, zero_mul, sub_zero]

/-- Dual-number expansion of `[1 + ε; q]_\infty = -ε (q; q)_\infty^2`. -/
theorem dual_qBracketUnit_one_add_eps_at_one {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    let emb := dualEmb K
    let ueps : ((DualNumber K)⸨X⸩)ˣ :=
      ⟨1 + HahnSeries.C DualNumber.eps, 1 - HahnSeries.C DualNumber.eps, by
        have he2 : (HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) ^ 2 = 0 := by
          rw [sq, ← map_mul HahnSeries.C, DualNumber.eps_mul_eps, map_zero]
        linear_combination -he2, by
        have he2 : (HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) ^ 2 = 0 := by
          rw [sq, ← map_mul HahnSeries.C, DualNumber.eps_mul_eps, map_zero]
        linear_combination -he2⟩
    qBracketUnit ueps (emb q) = -HahnSeries.C DualNumber.eps * emb (jSeries 1 q ^ 2) := by
  intro emb ueps
  have he2 : (HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) ^ 2 = 0 := by
    rw [sq, ← map_mul HahnSeries.C, DualNumber.eps_mul_eps, map_zero]
  have hq_emb : 0 < (emb q).orderTop := by
    dsimp [emb, dualEmb]; rw [HahnSeries.mapRingHom_apply]
    rwa [orderTop_map_of_injective q TrivSqZeroExt.inl_injective]
  have hc : ∀ n : ℕ, q * q ^ n ≠ 1 := fun n hn ↦ by
    by_cases hq0 : q = 0
    · simp [hq0] at hn
    have hord : 0 < (q ^ (n + 1)).orderTop :=
      (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < ↑(n + 1))).trans_le
        (orderTop_pow_ge_nat hq0 hq (n + 1))
    rw [pow_succ', hn, orderTop_one] at hord; exact lt_irrefl _ hord
  have hp1 := dualSnd_qPochInf_one_add_eps hq hc (1 : K)
  have hp2 := dualSnd_qPochInf_one_add_eps hq hc (-1 : K)
  rw [qBracketUnit_def, qPochInf_succ_left _ hq_emb]
  have hueps : (ueps : (DualNumber K)⸨X⸩) = 1 + HahnSeries.C DualNumber.eps := rfl
  have hueps_inv : (↑ueps⁻¹ : (DualNumber K)⸨X⸩) = 1 - HahnSeries.C DualNumber.eps := rfl
  have heps1 : HahnSeries.C (TrivSqZeroExt.inr (1 : K)) =
      (HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) := rfl
  have heps_neg1 : HahnSeries.C (TrivSqZeroExt.inr (-1 : K)) =
      -(HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) := by
    rw [TrivSqZeroExt.inr_neg, map_neg]; rfl
  dsimp only at hp1 hp2
  rw [heps1] at hp1; rw [heps_neg1] at hp2
  rw [hueps, hueps_inv,
    show (1 + HahnSeries.C DualNumber.eps) * emb q =
      emb q * (1 + HahnSeries.C DualNumber.eps) by ring,
    show emb q * (1 - HahnSeries.C DualNumber.eps) =
      emb q * (1 + -HahnSeries.C DualNumber.eps) by rw [← sub_eq_add_neg],
    hp1, hp2]
  have hj : jSeries 1 q = qPochInf q q := by simp [jSeries_def]
  rw [hj, sq, map_mul]
  have h1s : (1 : (DualNumber K)⸨X⸩) - (1 + HahnSeries.C DualNumber.eps) =
      -HahnSeries.C DualNumber.eps := by ring
  rw [h1s]
  have he3 : (HahnSeries.C (DualNumber.eps : DualNumber K) : (DualNumber K)⸨X⸩) ^ 3 = 0 := by
    rw [pow_succ, he2, zero_mul]
  calc -HahnSeries.C DualNumber.eps *
        (emb (qPochInf q q) *
          (1 - HahnSeries.C DualNumber.eps * emb (geomLambertFamily q q).hsum)) *
        (emb (qPochInf q q) *
          (1 - -HahnSeries.C DualNumber.eps * emb (geomLambertFamily q q).hsum))
      = -(HahnSeries.C DualNumber.eps * (emb (qPochInf q q) * emb (qPochInf q q))) +
          (HahnSeries.C DualNumber.eps ^ 3) *
            ((emb (qPochInf q q) * emb (qPochInf q q)) *
              (emb (geomLambertFamily q q).hsum * emb (geomLambertFamily q q).hsum)) := by ring
    _ = -HahnSeries.C DualNumber.eps * (emb (qPochInf q q) * emb (qPochInf q q)) := by
        rw [he3, zero_mul, add_zero]; ring

end DualDiff

end Papers.arxiv_2307_09853
