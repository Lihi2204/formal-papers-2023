module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Bounds
   for orders of zeros of a class of Eisenstein series and their applications on dual pairs of
   eta quotients", arXiv:2306.10218, https://arxiv.org/abs/2306.10218, DOI:
   https://doi.org/10.1090/proc/16533. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10218.EtaCuspOrder
import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Explicit Power-of-Two Eta-Quotient and Eisenstein Series Identities

Explicit Eisenstein series expansions, `ModularForm` packagings, and `eisensteinSpace` membership
proofs for all 4 weight-4 and all 11 power-of-2 weight-2 eta quotients listed in Corollary 1.4
(`etaqlist`) of Akbary–Aygin (`arXiv:2306.10218`), together with the erratum witness showing that
the printed first item `η(z)^8 / η(z)^4 = η(z)^4` does not belong to `ℰ_2(p^m)`.

## Source correspondence

- `main.tex` (`arXiv:2306.10218`, Section 1, Corollary `\label{etaqlist}`, items (1) and (2)).
- All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped ArithmeticFunction.sigma MatrixGroups ModularForm Manifold Pointwise Topology
open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane

namespace Papers.arxiv_2306_10218

/-! ### Exponent helpers for levels `2, 4, 8, 16` -/

/-- Exponent function supported on divisors `{1, 2}` of `2`. -/
def etaExp2 (a₁ a₂ : ℤ) (t : ℕ) : ℤ := if t = 1 then a₁ else if t = 2 then a₂ else 0
theorem etaExp2_def (a₁ a₂ : ℤ) :
    etaExp2 a₁ a₂ = fun t ↦ if t = 1 then a₁ else if t = 2 then a₂ else 0 := by rfl

/-- Exponent function supported on divisors `{1, 2, 4}` of `4`. -/
def etaExp4 (a₁ a₂ a₄ : ℤ) (t : ℕ) : ℤ :=
  if t = 1 then a₁ else if t = 2 then a₂ else if t = 4 then a₄ else 0
theorem etaExp4_def (a₁ a₂ a₄ : ℤ) : etaExp4 a₁ a₂ a₄ =
    fun t ↦ if t = 1 then a₁ else if t = 2 then a₂ else if t = 4 then a₄ else 0 := by rfl

/-- Exponent function supported on divisors `{1, 2, 4, 8}` of `8`. -/
def etaExp8 (a₁ a₂ a₄ a₈ : ℤ) (t : ℕ) : ℤ :=
  if t = 1 then a₁ else if t = 2 then a₂ else if t = 4 then a₄ else if t = 8 then a₈ else 0
theorem etaExp8_def (a₁ a₂ a₄ a₈ : ℤ) : etaExp8 a₁ a₂ a₄ a₈ = fun t ↦
    if t = 1 then a₁ else if t = 2 then a₂ else if t = 4 then a₄ else if t = 8 then a₈ else 0 := by
  rfl

/-- Exponent function supported on divisors `{1, 2, 4, 8, 16}` of `16`. -/
def etaExp16 (a₁ a₂ a₄ a₈ a₁₆ : ℤ) (t : ℕ) : ℤ :=
  if t = 1 then a₁ else if t = 2 then a₂ else if t = 4 then a₄ else if t = 8 then a₈
  else if t = 16 then a₁₆ else 0
theorem etaExp16_def (a₁ a₂ a₄ a₈ a₁₆ : ℤ) : etaExp16 a₁ a₂ a₄ a₈ a₁₆ = fun t ↦
    if t = 1 then a₁ else if t = 2 then a₂ else if t = 4 then a₄ else if t = 8 then a₈
    else if t = 16 then a₁₆ else 0 := by rfl

private lemma divs_2 : Nat.divisors 2 = {1, 2} := by decide
private lemma divs_4 : Nat.divisors 4 = {1, 2, 4} := by decide
private lemma divs_8 : Nat.divisors 8 = {1, 2, 4, 8} := by decide
private lemma divs_16 : Nat.divisors 16 = {1, 2, 4, 8, 16} := by decide

@[simp] theorem etaQuotient_two_eq (a₁ a₂ : ℤ) (z : ℍ) : etaQuotient 2 (etaExp2 a₁ a₂) z =
    ModularForm.eta (z : ℂ) ^ a₁ * ModularForm.eta (2 * (z : ℂ)) ^ a₂ := by
  rw [etaQuotient_def, divs_2]; simp [etaExp2]

@[simp] theorem etaQuotient_four_eq (a₁ a₂ a₄ : ℤ) (z : ℍ) :
    etaQuotient 4 (etaExp4 a₁ a₂ a₄) z = ModularForm.eta (z : ℂ) ^ a₁ *
      ModularForm.eta (2 * (z : ℂ)) ^ a₂ * ModularForm.eta (4 * (z : ℂ)) ^ a₄ := by
  rw [etaQuotient_def, divs_4]; simp [etaExp4, mul_assoc]

@[simp] theorem etaQuotient_eight_eq (a₁ a₂ a₄ a₈ : ℤ) (z : ℍ) :
    etaQuotient 8 (etaExp8 a₁ a₂ a₄ a₈) z =
      ModularForm.eta (z : ℂ) ^ a₁ * ModularForm.eta (2 * (z : ℂ)) ^ a₂ *
        ModularForm.eta (4 * (z : ℂ)) ^ a₄ * ModularForm.eta (8 * (z : ℂ)) ^ a₈ := by
  rw [etaQuotient_def, divs_8]; simp [etaExp8, mul_assoc]

@[simp] theorem etaQuotient_sixteen_eq (a₁ a₂ a₄ a₈ a₁₆ : ℤ) (z : ℍ) :
    etaQuotient 16 (etaExp16 a₁ a₂ a₄ a₈ a₁₆) z =
      ModularForm.eta (z : ℂ) ^ a₁ * ModularForm.eta (2 * (z : ℂ)) ^ a₂ *
        ModularForm.eta (4 * (z : ℂ)) ^ a₄ * ModularForm.eta (8 * (z : ℂ)) ^ a₈ *
        ModularForm.eta (16 * (z : ℂ)) ^ a₁₆ := by
  rw [etaQuotient_def, divs_16]; simp [etaExp16, mul_assoc]

/-! ### Private eta-quotient algebra, Sturm-bound, and `q`-expansion infrastructure -/

private lemma etaQuotient_mul_eq (N : ℕ) (r s : ℕ → ℤ) (z : ℍ) :
    etaQuotient N r z * etaQuotient N s z = etaQuotient N (fun t ↦ r t + s t) z := by
  rw [etaQuotient_def, etaQuotient_def, etaQuotient_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t ht ↦ (zpow_add₀ ?_ (r t) (s t)).symm
  rw [← coe_scaleUHP t (Nat.pos_of_mem_divisors ht) z]
  exact ModularForm.eta_ne_zero (scaleUHP t (Nat.pos_of_mem_divisors ht) z).im_pos
private lemma etaQuotient_pow_eq (N : ℕ) (r : ℕ → ℤ) (k : ℕ) (z : ℍ) :
    etaQuotient N r z ^ k = etaQuotient N (fun t ↦ (k : ℤ) * r t) z := by
  rw [etaQuotient_def, etaQuotient_def, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun t _ ↦ by rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm (r t)]
private lemma etaQuotient_div_congr {N : ℕ} {r s : ℕ → ℤ} {S : Finset ℕ}
    (hS : N.divisors = S) (h : ∀ t ∈ S, r t = s t) (z : ℍ) :
    etaQuotient N r z = etaQuotient N s z := by
  rw [etaQuotient_def, etaQuotient_def]
  exact Finset.prod_congr rfl fun t ht ↦ by rw [h t (hS ▸ ht)]
private lemma etaQuotient_scale_dvd {d M N : ℕ} (hd : 0 < d) (hM : 0 < M) (hN : 0 < N)
    (hdM : d * M ∣ N) (r : ℕ → ℤ) (z : ℍ) : etaQuotient M r (scaleUHP d hd z) =
      etaQuotient N (fun t ↦ if d ∣ t ∧ t / d ∣ M then r (t / d) else 0) z := by
  rw [etaQuotient_def, etaQuotient_def]
  have hmap : ∀ t ∈ M.divisors, d * t ∈ N.divisors := fun t ht ↦
    Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_left d (Nat.dvd_of_mem_divisors ht)).trans hdM, hN.ne'⟩
  rw [← Finset.prod_subset (s₁ := M.divisors.image (d * ·)) (Finset.image_subset_iff.mpr hmap)]
  · rw [Finset.prod_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd h)]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have hdt : d ∣ d * t ∧ (d * t) / d ∣ M :=
      ⟨dvd_mul_right d t, by rw [Nat.mul_div_cancel_left t hd]; exact Nat.dvd_of_mem_divisors ht⟩
    rw [coe_scaleUHP, ite_eq_left_iff.mpr (fun h ↦ absurd hdt h), Nat.mul_div_cancel_left t hd]
    push_cast; ring_nf
  · intro t _ hnot
    have hnd : ¬ (d ∣ t ∧ t / d ∣ M) := fun ⟨⟨k, hk⟩, hkd⟩ ↦ by
      rw [hk, Nat.mul_div_cancel_left k hd] at hkd
      exact hnot (Finset.mem_image.mpr ⟨k, Nat.mem_divisors.mpr ⟨hkd, hM.ne'⟩, hk.symm⟩)
    simp [hnd]

private lemma eq_of_sturm_bound_Gamma0 {N : ℕ} [NeZero N] {k : ℤ} {B : ℕ}
    (hB : (k * ((Gamma0 N).index : ℤ)).toNat / 12 ≤ B)
    {f g : ModularForm ((Gamma0 N).map (mapGL ℝ)) k}
    (h : ∀ i ≤ B, (qExpansion 1 f).coeff i = (qExpansion 1 g).coeff i) : f = g := by
  refine ModularForm.eq_of_sturm_bound f g fun i hi ↦ ?_
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0 N]
  have hcard : Nat.card (𝒮ℒ ⧸ ((Gamma0 N).map (mapGL ℝ)).subgroupOf 𝒮ℒ) = (Gamma0 N).index := by
    rw [← Subgroup.index_eq_card, ← Subgroup.relIndex, MonoidHom.range_eq_map (mapGL ℝ),
      ← Subgroup.relIndex_comap,
      Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
      Subgroup.relIndex_top_right]
  rw [hcard] at hi; exact h i (hi.trans hB)
private lemma sturm_pow2 {m : ℕ} (hm : 0 < m) {k : ℤ} {B : ℕ}
    (hB : (k * ((2 ^ (m - 1) * 3 : ℕ) : ℤ)).toNat / 12 ≤ B) :
    (k * ((Gamma0 (2 ^ m)).index : ℤ)).toNat / 12 ≤ B := by
  simpa [CongruenceSubgroup.Gamma0_prime_power_index 2 Nat.prime_two m hm] using hB
private lemma qExp_add {N : ℕ} {k : ℤ} (f g : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) :
    qExpansion 1 (⇑(f + g)) = qExpansion 1 f + qExpansion 1 g := by
  rw [FunLike.coe_add,
    ModularForm.qExpansion_add one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map N)]
private lemma qExp_smul_coeff {N : ℕ} {k : ℤ} (c : ℂ)
    (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 (⇑(c • f))).coeff n = c * (qExpansion 1 f).coeff n := by
  rw [FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map N),
    PowerSeries.coeff_smul, smul_eq_mul]
private lemma qExp_zero_coeff {N : ℕ} {k : ℤ} (n : ℕ) :
    (qExpansion 1 (0 : ModularForm ((Gamma0 N).map (mapGL ℝ)) k)).coeff n = 0 := by
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (0 : ℂ) • Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      ((0 : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) τ) := fun _ ↦ by simp
  simpa using (ModularFormClass.qExpansion_coeff_unique one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map N) hsum n).symm
private lemma qExp_conv_Z {N B : ℕ} {a b : ℤ} {c₁ c₂ : ℕ → ℤ} {d₁ d₂ : ℂ}
    {f : ModularForm ((Gamma0 N).map (mapGL ℝ)) a}
    {g : ModularForm ((Gamma0 N).map (mapGL ℝ)) b}
    (hf : ∀ n ≤ B, (qExpansion 1 f).coeff n = (c₁ n : ℂ) / d₁)
    (hg : ∀ n ≤ B, (qExpansion 1 g).coeff n = (c₂ n : ℂ) / d₂) {i : ℕ} (hi : i ≤ B) :
    (qExpansion 1 (f.mul g)).coeff i =
      ((∑ j ∈ Finset.range (i + 1), c₁ j * c₂ (i - j) : ℤ) : ℂ) / (d₁ * d₂) := by
  rw [ModularForm.qExpansion_mul one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map N),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ (qExpansion 1 f).coeff x * (qExpansion 1 g).coeff y)]
  push_cast [Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have := Finset.mem_range.mp hj; rw [hf j (by omega), hg (i - j) (by omega)]; ring

private lemma qExpansion_coeff_eisensteinScaleMF_four (N d : ℕ) (hd0 : 0 < d) (hdN : d ∣ N)
    (n : ℕ) : (qExpansion 1 (eisensteinScaleMF N 4 (by decide) d hd0 hdN)).coeff n =
      if d ∣ n then (if n / d = 0 then (1 / 240 : ℂ) else (σ 3 (n / d) : ℂ)) else 0 := by
  have hb4 : bernoulli 4 = -1 / 30 := by
    norm_num [bernoulli_eq_bernoulli'_of_ne_one, bernoulli', Finset.sum_range_succ, Nat.choose]
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦
      (if d ∣ m then (if m / d = 0 then (1 / 240 : ℂ) else (σ 3 (m / d) : ℂ)) else 0) •
        Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (eisensteinScaleMF N 4 (by decide) d hd0 hdN τ) := fun τ ↦ by
    rw [eisensteinScaleMF_apply]
    refine (Function.Injective.hasSum_iff (mul_right_injective₀ hd0.ne') fun m hm ↦ by
      simp [show ¬ d ∣ m from fun ⟨j, hj⟩ ↦ hm ⟨j, hj.symm⟩]).mp
      ((hasSum_eisensteinSeries (k := 4) ⟨2, rfl⟩ (by decide) (scaleUHP d hd0 τ)).congr_fun
        fun m ↦ ?_)
    have hq : Function.Periodic.qParam 1 (scaleUHP d hd0 τ : ℂ) ^ m =
        Function.Periodic.qParam 1 (τ : ℂ) ^ (d * m) := by
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, coe_scaleUHP,
        ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp only [Function.comp_apply, dvd_mul_right d m, ite_true, Nat.mul_div_cancel_left m hd0,
      smul_eq_mul, hq]
    by_cases hm : m = 0
    · subst hm; simp [eisensteinSeriesCoeff_zero, hb4]; norm_num
    · simp [hm]
  exact (ModularFormClass.qExpansion_coeff_unique one_pos
    (TauCeti.one_mem_strictPeriods_Gamma0_map N) hsum n).symm

/-! ### Private `atImInfty` limit and root-of-unity infrastructure -/

private lemma etaQuotient_div_qParam_tendsto_one (N : ℕ) (r : ℕ → ℤ) (m : ℕ)
    (hm : etaQOrder24 N r = 24 * (m : ℤ)) :
    Tendsto (fun z : ℍ ↦ etaQuotient N r z / Function.Periodic.qParam 1 z ^ m)
      atImInfty (𝓝 1) := by
  let q_of (t : ℕ) (z : ℍ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) * (z : ℂ)))
  have hfac : ∀ t ∈ N.divisors, Tendsto (fun z : ℍ ↦
      (∏' n : ℕ, (1 - q_of t z ^ (n + 1))) ^ r t) atImInfty (𝓝 (1 : ℂ)) := fun t ht ↦ by
    have ht0 : 0 < t := Nat.pos_of_mem_divisors ht
    have hscale : Tendsto (scaleUHP t ht0) atImInfty atImInfty := by
      rw [UpperHalfPlane.atImInfty, tendsto_comap_iff,
        show UpperHalfPlane.im ∘ scaleUHP t ht0 = fun z : ℍ ↦ (t : ℝ) * z.im by
          ext z; change ((scaleUHP t ht0 z : ℍ) : ℂ).im = _
          rw [coe_scaleUHP, Complex.mul_im]; simp]
      exact (Filter.tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).const_mul_atTop
        (by exact_mod_cast ht0)
    have hq : Tendsto (q_of t) atImInfty (𝓝 0) :=
      ((UpperHalfPlane.qParam_tendsto_atImInfty one_pos).comp hscale).congr fun z ↦ by
        simp [q_of, Function.Periodic.qParam, coe_scaleUHP]
    have h1 := TauCeti.tendsto_tprod_one_sub_pow_mul (w := fun _ : ℍ ↦ (1 : ℂ)) hq (by simpa)
    simpa using (h1.congr (fun _ ↦ by simp)).zpow₀ (r t) (Or.inl one_ne_zero)
  refine (by simpa only [Finset.prod_const_one] using tendsto_finsetProd N.divisors hfac :
    Tendsto _ _ _).congr fun z ↦ ?_
  have hsplit : etaQuotient N r z =
      (∏ t ∈ N.divisors, Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) * (z : ℂ)) / 24) ^ r t) *
      (∏ t ∈ N.divisors, (∏' n : ℕ, (1 - q_of t z ^ (n + 1))) ^ r t) := by
    rw [etaQuotient_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ ↦ by rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, mul_zpow]
  have hexp : ∏ t ∈ N.divisors,
      Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) * (z : ℂ)) / 24) ^ r t =
      Function.Periodic.qParam 1 z ^ m := by
    rw [Finset.prod_congr rfl (fun t _ ↦ show Complex.exp _ ^ r t =
        Complex.exp (((t : ℤ) * r t : ℤ) * (2 * Real.pi * Complex.I * (z : ℂ) / 24)) by
          rw [← Complex.exp_int_mul]; congr 1; push_cast; ring),
      ← Complex.exp_sum, ← Finset.sum_mul,
      show (∑ t ∈ N.divisors, (((t : ℤ) * r t : ℤ) : ℂ)) = ((24 * (m : ℤ) : ℤ) : ℂ) by
        rw [← Int.cast_sum, ← etaQOrder24_def, hm]]
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hsplit, hexp, mul_div_cancel_left₀ _ (pow_ne_zero m (Function.Periodic.qParam_ne_zero _))]

private lemma eq_of_pow_eq_of_tendsto_Z {N : ℕ} {k : ℤ} {c : ℕ → ℤ} {D : ℤ}
    (F : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) (r : ℕ → ℤ) {p m : ℕ} (hp : 0 < p)
    (hD : (D : ℂ) ≠ 0) (hpow : ∀ z : ℍ, F z ^ p = etaQuotient N r z ^ p)
    (hm : etaQOrder24 N r = 24 * (m : ℤ))
    (hFc : ∀ n ≤ 1, (qExpansion 1 F).coeff n = (c n : ℂ) / (D : ℂ))
    (hc : m = 0 ∧ c 0 = D ∨ m = 1 ∧ c 0 = 0 ∧ c 1 = D) (z : ℍ) : F z = etaQuotient N r z := by
  have : Fact (IsCusp OnePoint.infty ((Gamma0 N).map (mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map N)⟩
  have hF_tend : Tendsto (fun w : ℍ ↦ F w / Function.Periodic.qParam 1 w ^ m) atImInfty (𝓝 1) := by
    rcases hc with ⟨rfl, h0⟩ | ⟨rfl, h0, h1⟩
    · simpa [hFc 0 (by decide), h0, div_self hD] using
        UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion one_pos
          (fun τ ↦ ModularForm.hasSum_qExpansion F one_pos
            (TauCeti.one_mem_strictPeriods_Gamma0_map N) τ)
    · have hper := SlashInvariantFormClass.periodic_comp_ofComplex F
        (TauCeti.one_mem_strictPeriods_Gamma0_map N)
      have hana := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper F.holo'
        (ModularFormClass.bdd_at_infty F)
      simpa [hFc 1 (by decide), h1, div_self hD] using
        TauCeti.UpperHalfPlane.tendsto_div_qParam_atImInfty one_pos hper hana.differentiableAt
          (by rw [hFc 0 (by decide), h0]; simp)
  let g : ℍ → ℂ := fun w ↦ F w / etaQuotient N r w
  have hg : Continuous g := (ModularFormClass.continuous F).div
    (etaQuotient_mdifferentiable N r).continuous (etaQuotient_ne_zero N r)
  have hconst : ∀ w : ℍ, g w = g UpperHalfPlane.I := by
    let S : Finset ℂ := (Polynomial.X ^ p - Polynomial.C (1 : ℂ)).roots.toFinset
    have hmem : ∀ w : ℍ, g w ∈ S := fun w ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hp (1 : ℂ))]
      simp [Polynomial.IsRoot.def, g, div_pow, hpow w,
        div_self (pow_ne_zero p (etaQuotient_ne_zero N r w))]
    have hUc : IsClosed ({w : ℍ | g w = g UpperHalfPlane.I} : Set ℍ)ᶜ := by
      rw [show ({w : ℍ | g w = g UpperHalfPlane.I} : Set ℍ)ᶜ =
          ⋃ c ∈ S.erase (g UpperHalfPlane.I), {w : ℍ | g w = c} by
        ext w; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_erase]
        exact ⟨fun hne ↦ ⟨g w, ⟨hne, hmem w⟩, rfl⟩, fun ⟨c, ⟨hne, _⟩, hc⟩ ↦ hc ▸ hne⟩]
      exact (S.erase (g UpperHalfPlane.I)).finite_toSet.isClosed_biUnion fun _ _ ↦
        isClosed_eq hg continuous_const
    exact Set.eq_univ_iff_forall.mp ((isClopen_iff.mp
      ⟨isClosed_eq hg continuous_const, isClosed_compl_iff.mp hUc⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨UpperHalfPlane.I, rfl⟩))
  have hg_tend : Tendsto g atImInfty (𝓝 1) := by
    have hdiv := hF_tend.div (etaQuotient_div_qParam_tendsto_one N r m hm) one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr fun w ↦ div_div_div_cancel_right₀
      (pow_ne_zero m (Function.Periodic.qParam_ne_zero (w : ℂ))) (F w) (etaQuotient N r w)
  exact (div_eq_one_iff_eq (etaQuotient_ne_zero N r z)).mp ((hconst z).trans
    (tendsto_nhds_unique (tendsto_const_nhds.congr fun w ↦ (hconst w).symm) hg_tend))

/-! ### Computable integer `q`-coefficients and Eisenstein combination builders -/

private abbrev C4 := ℤ × ℤ × ℤ
private abbrev C2 := ℤ × ℤ × ℤ × ℤ
private abbrev ok4 (N : ℕ) (a : C4) : Prop := 2 ∣ N ∧ (¬ 4 ∣ N → a.2.2 = 0)
private abbrev ok2 (N : ℕ) (a : C2) : Prop :=
  4 ∣ N ∧ (¬ 8 ∣ N → a.2.2.1 = 0) ∧ (¬ 16 ∣ N → a.2.2.2 = 0)

private def sig1 : ℕ → ℤ
  | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 7 | 5 => 6 | 6 => 12 | 7 => 8 | 8 => 15 | _ => 0
private def sig3 : ℕ → ℤ
  | 1 => 1 | 2 => 9 | 3 => 28 | _ => 0
private def discC : ℕ → ℤ
  | 1 => 1 | 2 => -24 | 3 => 252 | _ => 0
private def e4TermZ (d n : ℕ) : ℤ :=
  if d ∣ n then (if n / d = 0 then 1 else 240 * sig3 (n / d)) else 0
private def e4CoeffZ (a : C4) (n : ℕ) : ℤ :=
  a.1 * e4TermZ 1 n + a.2.1 * e4TermZ 2 n + a.2.2 * e4TermZ 4 n
private def e2TermZ (d n : ℕ) : ℤ :=
  if n = 0 then (d : ℤ) - 1 else 24 * (sig1 n - if d ∣ n then (d : ℤ) * sig1 (n / d) else 0)
private def e2CoeffZ (a : C2) (n : ℕ) : ℤ :=
  a.1 * e2TermZ 2 n + a.2.1 * e2TermZ 4 n + a.2.2.1 * e2TermZ 8 n + a.2.2.2 * e2TermZ 16 n

private noncomputable def e4Term (N d : ℕ) (hd0 : 0 < d) (a : ℤ) :
    ModularForm ((Gamma0 N).map (mapGL ℝ)) 4 :=
  if h : d ∣ N then (a : ℂ) • eisensteinScaleMF N 4 (by decide) d hd0 h else 0
private lemma e4Term_mem {N : ℕ} [NeZero N] (d : ℕ) (hd0 : 0 < d) (a : ℤ) :
    e4Term N d hd0 a ∈ eisensteinSpace 4 N := by
  dsimp only [e4Term]; split_ifs with h
  · simpa using rat_smul_mem_eisensteinSpace (a : ℚ)
      (eisensteinScaleMF_mem_eisensteinSpace (N := N) (k := 4) (by decide) hd0 h)
  · exact zero_mem_eisensteinSpace 4 N
private lemma e4Term_apply (N d : ℕ) (hd0 : 0 < d) (a : ℤ) (z : ℍ) : e4Term N d hd0 a z =
    if d ∣ N then (a : ℂ) * eisensteinSeries 4 (scaleUHP d hd0 z) else 0 := by
  dsimp only [e4Term]; split_ifs
  · rw [smul_apply, smul_eq_mul, eisensteinScaleMF_apply]
  · simp
private lemma e4Term_coeff {N : ℕ} (d : ℕ) (hd0 : 0 < d) (a : ℤ)
    (ha : ¬ d ∣ N → a = 0) {n : ℕ} (hn : n ≤ 3) :
    (qExpansion 1 (e4Term N d hd0 a)).coeff n = (a : ℂ) * ((e4TermZ d n : ℂ) / 240) := by
  have hsig : ∀ m ≤ 3, (sig3 m : ℂ) = (σ 3 m : ℂ) := fun m hm ↦ by
    exact_mod_cast (by interval_cases m <;> decide : sig3 m = (σ 3 m : ℤ))
  by_cases hdN : d ∣ N
  · rw [show e4Term N d hd0 a = (a : ℂ) • eisensteinScaleMF N 4 (by decide) d hd0 hdN by
        simp [e4Term, hdN], qExp_smul_coeff, qExpansion_coeff_eisensteinScaleMF_four, e4TermZ]
    have hnd : n / d ≤ 3 := (Nat.div_le_self n d).trans hn; split_ifs <;> simp [hsig _ hnd]
  · rw [show e4Term N d hd0 a = 0 by simp [e4Term, hdN], ha hdN, qExp_zero_coeff]; simp
private noncomputable def e4Form (N : ℕ) (a : C4) : ModularForm ((Gamma0 N).map (mapGL ℝ)) 4 :=
  e4Term N 1 (by decide) a.1 + (e4Term N 2 (by decide) a.2.1 + e4Term N 4 (by decide) a.2.2)
private lemma e4Form_mem {N : ℕ} [NeZero N] (a : C4) : e4Form N a ∈ eisensteinSpace 4 N :=
  add_mem_eisensteinSpace (e4Term_mem _ _ _)
    (add_mem_eisensteinSpace (e4Term_mem _ _ _) (e4Term_mem _ _ _))
private lemma e4Form_apply {N : ℕ} (a : C4) (z : ℍ) : e4Form N a z =
    (if 1 ∣ N then (a.1 : ℂ) * eisensteinSeries 4 z else 0) +
    ((if 2 ∣ N then (a.2.1 : ℂ) * eisensteinSeries 4 (scaleUHP 2 (by decide) z) else 0) +
     (if 4 ∣ N then (a.2.2 : ℂ) * eisensteinSeries 4 (scaleUHP 4 (by decide) z) else 0)) := by
  simp only [e4Form, add_apply, e4Term_apply N 1 (by decide), e4Term_apply N 2 (by decide),
    e4Term_apply N 4 (by decide), scaleUHP_one]
private lemma e4Form_coeff {N : ℕ} {a : C4} (hN : ok4 N a) {n : ℕ} (hn : n ≤ 3) :
    (qExpansion 1 (e4Form N a)).coeff n = (e4CoeffZ a n : ℂ) / 240 := by
  rw [e4Form, qExp_add, qExp_add, map_add, map_add,
    e4Term_coeff 1 (by decide) a.1 (fun h ↦ absurd (one_dvd N) h) hn,
    e4Term_coeff 2 (by decide) a.2.1 (fun h ↦ absurd hN.1 h) hn,
    e4Term_coeff 4 (by decide) a.2.2 hN.2 hn, e4CoeffZ]; push_cast; ring

private noncomputable def e2Term (N d : ℕ) (hd1 : 1 < d) (a : ℤ) :
    ModularForm ((Gamma0 N).map (mapGL ℝ)) 2 :=
  if h : d ∣ N then ((a : ℂ) / 2) • eisensteinDiffMF N d hd1 h else 0
private lemma e2Term_mem {N : ℕ} [NeZero N] (d : ℕ) (hd1 : 1 < d) (a : ℤ) :
    e2Term N d hd1 a ∈ eisensteinSpace 2 N := by
  dsimp only [e2Term]; split_ifs with h
  · simpa using rat_smul_mem_eisensteinSpace ((a : ℚ) / 2)
      (eisensteinDiffMF_mem_eisensteinSpace hd1 h)
  · exact zero_mem_eisensteinSpace 2 N
private lemma e2Term_apply (N d : ℕ) (hd0 : 0 < d) (hd1 : 1 < d) (a : ℤ) (z : ℍ) :
    e2Term N d hd1 a z = if d ∣ N then ((a : ℂ) / 2) *
      (eisensteinSeries 2 z - (d : ℂ) * eisensteinSeries 2 (scaleUHP d hd0 z)) else 0 := by
  dsimp only [e2Term]; split_ifs <;> simp [smul_apply, eisensteinDiffMF_apply]
private lemma e2Term_coeff {N : ℕ} (d : ℕ) (hd1 : 1 < d) (a : ℤ)
    (ha : ¬ d ∣ N → a = 0) {n : ℕ} (hn : n ≤ 8) :
    (qExpansion 1 (e2Term N d hd1 a)).coeff n = (a : ℂ) * ((e2TermZ d n : ℂ) / 48) := by
  have hsig : ∀ m ≤ 8, (sig1 m : ℂ) = (σ 1 m : ℂ) := fun m hm ↦ by
    exact_mod_cast (by interval_cases m <;> decide : sig1 m = (σ 1 m : ℤ))
  by_cases hdN : d ∣ N
  · rw [show e2Term N d hd1 a = ((a : ℂ) / 2) • eisensteinDiffMF N d hd1 hdN by
        simp [e2Term, hdN], qExp_smul_coeff, eisensteinDiffMF_def, qExp_smul_coeff,
      TauCeti.EisensteinSeries.qExpansion_coeff_correctedE2AtLevel N ⟨d, hd1, hdN⟩ n, e2TermZ]
    have hnd : n / d ≤ 8 := (Nat.div_le_self n d).trans hn
    split_ifs <;> simp [hsig _ hn, hsig _ hnd] <;> ring
  · rw [show e2Term N d hd1 a = 0 by simp [e2Term, hdN], ha hdN, qExp_zero_coeff]; simp
private noncomputable def e2Form (N : ℕ) (a : C2) : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2 :=
  e2Term N 2 (by decide) a.1 + (e2Term N 4 (by decide) a.2.1 +
    (e2Term N 8 (by decide) a.2.2.1 + e2Term N 16 (by decide) a.2.2.2))
private lemma e2Form_mem {N : ℕ} [NeZero N] (a : C2) : e2Form N a ∈ eisensteinSpace 2 N :=
  add_mem_eisensteinSpace (e2Term_mem _ _ _) (add_mem_eisensteinSpace (e2Term_mem _ _ _)
    (add_mem_eisensteinSpace (e2Term_mem _ _ _) (e2Term_mem _ _ _)))
private lemma e2Form_apply {N : ℕ} (a : C2) (z : ℍ) : e2Form N a z =
    (if 2 ∣ N then ((a.1 : ℂ) / 2) *
      (eisensteinSeries 2 z - 2 * eisensteinSeries 2 (scaleUHP 2 (by decide) z)) else 0) +
    ((if 4 ∣ N then ((a.2.1 : ℂ) / 2) *
      (eisensteinSeries 2 z - 4 * eisensteinSeries 2 (scaleUHP 4 (by decide) z)) else 0) +
    ((if 8 ∣ N then ((a.2.2.1 : ℂ) / 2) *
      (eisensteinSeries 2 z - 8 * eisensteinSeries 2 (scaleUHP 8 (by decide) z)) else 0) +
     (if 16 ∣ N then ((a.2.2.2 : ℂ) / 2) *
      (eisensteinSeries 2 z - 16 * eisensteinSeries 2 (scaleUHP 16 (by decide) z)) else 0))) := by
  simp only [e2Form, add_apply, e2Term_apply N 2 (by decide), e2Term_apply N 4 (by decide),
    e2Term_apply N 8 (by decide), e2Term_apply N 16 (by decide)]; norm_num
private lemma e2Form_coeff {N : ℕ} {a : C2} (hN : ok2 N a) {n : ℕ} (hn : n ≤ 8) :
    (qExpansion 1 (e2Form N a)).coeff n = (e2CoeffZ a n : ℂ) / 48 := by
  rw [e2Form, qExp_add, qExp_add, qExp_add, map_add, map_add, map_add,
    e2Term_coeff 2 (by decide) a.1 (fun h ↦ absurd (dvd_trans (by decide) hN.1) h) hn,
    e2Term_coeff 4 (by decide) a.2.1 (fun h ↦ absurd hN.1 h) hn,
    e2Term_coeff 8 (by decide) a.2.2.1 hN.2.1 hn,
    e2Term_coeff 16 (by decide) a.2.2.2 hN.2.2 hn, e2CoeffZ]; push_cast; ring

/-! ### Factored chaining theorems driven by computable integer Sturm checks -/

private lemma wt4_triple_eval {d : ℕ} [NeZero d] (hd : d ∣ 2) {a b c : C4}
    (hok : ok4 2 a ∧ ok4 2 b ∧ ok4 2 c)
    (hq : ∀ i ≤ 3, ∑ j ∈ Finset.range (i + 1), e4CoeffZ a j *
        ∑ k ∈ Finset.range (i - j + 1), e4CoeffZ b k * e4CoeffZ c (i - j - k) =
      13824000 * (if d ∣ i then discC (i / d) else 0)) (z : ℍ) :
    e4Form 2 a z * (e4Form 2 b z * e4Form 2 c z) = ModularForm.eta ((d : ℂ) * (z : ℂ)) ^ 24 := by
  have hdC : ∀ n ≤ 3, (qExpansion 1 ModularForm.discriminant).coeff n = (discC n : ℂ) := by
    intro n hn; interval_cases n
    · simpa [discC] using TauCeti.ModularForm.discriminant_qExpansion_coeff_zero
    · simpa [discC] using ModularForm.discriminant_qExpansion_coeff_one
    · simpa [discC] using TauCeti.ModularForm.discriminant_qExpansion_coeff_two
    · simpa [discC] using TauCeti.ModularForm.discriminant_qExpansion_coeff_three
  have hMF : ModularForm.mcast (by decide : (4 : ℤ) + (4 + 4) = 12)
      ((e4Form 2 a).mul ((e4Form 2 b).mul (e4Form 2 c))) = TauCeti.ModularForm.levelRaise d (by
        simpa [CongruenceSubgroup.Gamma0_one_top, Subgroup.map_top] using
          TauCeti.Gamma0_map_le_conjAct_scaleGL_of_dvd (M := 1) (d := d) (N := 2)
            (by simpa using hd)) (CuspForm.toModularFormₗ CuspForm.discriminant) := by
    refine eq_of_sturm_bound_Gamma0 (B := 3) (sturm_pow2 (m := 1) (by decide) (by decide))
      fun i hi ↦ ?_
    rw [ModularForm.qExpansion_mcast, qExp_conv_Z (B := 3) (fun _ h ↦ e4Form_coeff hok.1 h)
        (fun _ h ↦ qExp_conv_Z (B := 3) (fun _ h' ↦ e4Form_coeff hok.2.1 h')
          (fun _ h' ↦ e4Form_coeff hok.2.2 h') h) hi, hq i hi,
      TauCeti.ModularForm.qExpansion_levelRaise_coeff one_mem_strictPeriods_SL]
    change _ = if d ∣ i then (qExpansion 1 ModularForm.discriminant).coeff (i / d) else 0
    rw [hdC (i / d) ((Nat.div_le_self i d).trans hi)]; split_ifs <;> push_cast <;> ring
  have hz := congrFun (congrArg DFunLike.coe hMF) z
  change _ = TauCeti.ModularForm.levelRaise d _ (CuspForm.toModularFormₗ CuspForm.discriminant) z
    at hz
  rw [TauCeti.ModularForm.levelRaise_apply, ← scaleUHP_def d (NeZero.pos d)] at hz
  change _ = ModularForm.discriminant (scaleUHP d (NeZero.pos d) z) at hz
  rwa [← eta_pow_24_eq_discriminant, coe_scaleUHP] at hz

private lemma e2_mul_e4 {d M N B : ℕ} [NeZero d] [NeZero N] {a b : C2} {c : C4}
    (hpre : d * M ∣ N ∧ B ≤ 8 ∧ B / d ≤ 3 ∧ ok2 N a ∧ ok2 N b ∧ ok4 M c)
    (hB : (4 * ((Gamma0 N).index : ℤ)).toNat / 12 ≤ B)
    (hq : ∀ i ≤ B, 5 * ∑ j ∈ Finset.range (i + 1), e2CoeffZ a j * e2CoeffZ b (i - j) =
      48 * if d ∣ i then e4CoeffZ c (i / d) else 0) (z : ℍ) :
    e2Form N a z * e2Form N b z = e4Form M c (scaleUHP d (NeZero.pos d) z) := by
  have hmul : (e2Form N a).mul (e2Form N b) = TauCeti.ModularForm.levelRaise d
      (TauCeti.Gamma0_map_le_conjAct_scaleGL_of_dvd hpre.1) (e4Form M c) := by
    refine eq_of_sturm_bound_Gamma0 hB fun i hi ↦ ?_
    rw [qExp_conv_Z (B := B) (fun _ h ↦ e2Form_coeff hpre.2.2.2.1 (h.trans hpre.2.1))
        (fun _ h ↦ e2Form_coeff hpre.2.2.2.2.1 (h.trans hpre.2.1)) hi,
      TauCeti.ModularForm.qExpansion_levelRaise_coeff (TauCeti.one_mem_strictPeriods_Gamma0_map M),
      e4Form_coeff hpre.2.2.2.2.2 ((Nat.div_le_div_right hi).trans hpre.2.2.1)]
    have hqC : (5 : ℂ) * ((∑ j ∈ Finset.range (i + 1), e2CoeffZ a j * e2CoeffZ b (i - j) : ℤ) : ℂ)
        = (48 : ℂ) * (if d ∣ i then (e4CoeffZ c (i / d) : ℂ) else 0) := by
      have := congrArg (Int.cast (R := ℂ)) (hq i hi); split_ifs at this ⊢ <;> simpa using this
    split_ifs at hqC ⊢ <;> linear_combination hqC / 11520
  have h := congrFun (congrArg DFunLike.coe hmul) z
  change _ = TauCeti.ModularForm.levelRaise d _ (e4Form M c) z at h
  rwa [TauCeti.ModularForm.levelRaise_apply, ← scaleUHP_def d (NeZero.pos d)] at h

private lemma sq_e4_2 {d m : ℕ} [NeZero d] {a : C2} {c : C4} {rH s : ℕ → ℤ}
    (hH : ∀ w, e4Form 2 c w = etaQuotient 2 rH w)
    (hpre : d * 2 ∣ 4 ∧ ok2 4 a ∧ ok4 2 c ∧
      (∀ t ∈ ({1, 2, 4} : Finset ℕ), (if d ∣ t ∧ t / d ∣ 2 then rH (t / d) else 0) = 2 * s t) ∧
      (∑ t ∈ ({1, 2, 4} : Finset ℕ), (t : ℤ) * s t = 24 * (m : ℤ)) ∧
      (m = 0 ∧ e2CoeffZ a 0 = 48 ∨ m = 1 ∧ e2CoeffZ a 0 = 0 ∧ e2CoeffZ a 1 = 48))
    (hq : ∀ i ≤ 2, 5 * ∑ j ∈ Finset.range (i + 1), e2CoeffZ a j * e2CoeffZ a (i - j) =
      48 * if d ∣ i then e4CoeffZ c (i / d) else 0) (z : ℍ) :
    e2Form 4 a z = etaQuotient 4 s z := by
  obtain ⟨hd, ha, hc, he, hord, hm⟩ := hpre
  refine eq_of_pow_eq_of_tendsto_Z (e2Form 4 a) s (p := 2) (m := m) (D := 48) (by decide)
    (by norm_num) (fun w ↦ ?_) (by rw [etaQOrder24_def, divs_4]; exact hord)
    (fun _ h ↦ e2Form_coeff ha (h.trans (by decide))) hm z
  rw [sq, e2_mul_e4 (M := 2) (N := 4) (B := 2)
      ⟨hd, by decide, (Nat.div_le_self 2 d).trans (by decide), ha, ha, hc⟩
      (sturm_pow2 (m := 2) (by decide) (by decide)) hq w, hH _,
    etaQuotient_scale_dvd (NeZero.pos d) (by decide) (by decide) hd, etaQuotient_pow_eq]
  exact etaQuotient_div_congr divs_4 he w

private lemma div_e4_2 {d N B : ℕ} [NeZero d] [NeZero N] {S : Finset ℕ} (hS : N.divisors = S)
    (hB : (4 * ((Gamma0 N).index : ℤ)).toNat / 12 ≤ B) {a b : C2} {c : C4} {r₁ rH s : ℕ → ℤ}
    (hF₁ : ∀ w, e2Form N a w = etaQuotient N r₁ w) (hH : ∀ w, e4Form 2 c w = etaQuotient 2 rH w)
    (hpre : (d * 2 ∣ N ∧ B ≤ 8 ∧ B / d ≤ 3 ∧ ok2 N a ∧ ok2 N b ∧ ok4 2 c) ∧
      ∀ t ∈ S, r₁ t + s t = if d ∣ t ∧ t / d ∣ 2 then rH (t / d) else 0)
    (hq : ∀ i ≤ B, 5 * ∑ j ∈ Finset.range (i + 1), e2CoeffZ a j * e2CoeffZ b (i - j) =
      48 * if d ∣ i then e4CoeffZ c (i / d) else 0) (z : ℍ) : e2Form N b z = etaQuotient N s z := by
  have h := e2_mul_e4 hpre.1 hB hq z
  rw [hF₁ z, hH _, etaQuotient_scale_dvd (NeZero.pos d) (by decide) (NeZero.pos N) hpre.1.1] at h
  apply mul_left_cancel₀ (etaQuotient_ne_zero N r₁ z)
  rw [h, etaQuotient_mul_eq]; exact (etaQuotient_div_congr hS hpre.2 z).symm

private lemma mul_wt2_4 {a b : C2} {c : C4} {r₁ r₂ s : ℕ → ℤ}
    (hF₁ : ∀ w, e2Form 4 a w = etaQuotient 4 r₁ w) (hF₂ : ∀ w, e2Form 4 b w = etaQuotient 4 r₂ w)
    (hpre : ok2 4 a ∧ ok2 4 b ∧ ok4 4 c ∧ ∀ t ∈ ({1, 2, 4} : Finset ℕ), r₁ t + r₂ t = s t)
    (hq : ∀ i ≤ 2, 5 * ∑ j ∈ Finset.range (i + 1), e2CoeffZ a j * e2CoeffZ b (i - j) =
      48 * e4CoeffZ c i) (z : ℍ) : e4Form 4 c z = etaQuotient 4 s z := by
  have h := e2_mul_e4 (d := 1) (M := 4) (N := 4) (B := 2)
    ⟨by decide, by decide, by decide, hpre.1, hpre.2.1, hpre.2.2.1⟩
    (sturm_pow2 (m := 2) (by decide) (by decide)) (fun i hi ↦ by simpa using hq i hi) z
  rw [scaleUHP_one, hF₁ z, hF₂ z, etaQuotient_mul_eq] at h
  rw [← h]; exact etaQuotient_div_congr divs_4 hpre.2.2.2 z

private lemma sq_chain {M N m : ℕ} [NeZero N] {S : Finset ℕ} (hS : N.divisors = S)
    (hB : (4 * ((Gamma0 N).index : ℤ)).toNat / 12 ≤ M) {a b c : C2} {r₁ r₂ s : ℕ → ℤ}
    (hG : ∀ w, e2Form M b w = etaQuotient M r₁ w) (hH : ∀ w, e2Form M c w = etaQuotient M r₂ w)
    (hpre : (2 * M = N ∧ 0 < M ∧ M ≤ 8) ∧ ok2 N a ∧ ok2 M b ∧ ok2 M c ∧
      (∀ t ∈ S, (if t ∣ M then r₁ t else 0) + (if 2 ∣ t then r₂ (t / 2) else 0) = 2 * s t) ∧
      (∑ t ∈ S, (t : ℤ) * s t = 24 * (m : ℤ)) ∧
      (m = 0 ∧ e2CoeffZ a 0 = 48 ∨ m = 1 ∧ e2CoeffZ a 0 = 0 ∧ e2CoeffZ a 1 = 48))
    (hq : ∀ i ≤ M, ∑ j ∈ Finset.range (i + 1), e2CoeffZ a j * e2CoeffZ a (i - j) =
      ∑ j ∈ Finset.range (i + 1), e2CoeffZ b j * if 2 ∣ i - j then e2CoeffZ c ((i - j) / 2) else 0)
    (z : ℍ) : e2Form N a z = etaQuotient N s z := by
  obtain ⟨⟨h2M, hM, hM8⟩, hNa, hMb, hMc, he, hord, hm⟩ := hpre
  have hMN : M ∣ N := ⟨2, by omega⟩; have h2MN : 2 * M ∣ N := ⟨1, by omega⟩
  have hMF : (e2Form N a).mul (e2Form N a) =
      (ModularForm.restrict (Subgroup.map_mono (CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd hMN))
        (e2Form M b)).mul (TauCeti.ModularForm.levelRaise 2
          (TauCeti.Gamma0_map_le_conjAct_scaleGL_of_dvd h2MN) (e2Form M c)) := by
    refine eq_of_sturm_bound_Gamma0 hB fun i hi ↦ ?_
    have hG_c : ∀ n ≤ M, (qExpansion 1 (ModularForm.restrict
        (Subgroup.map_mono (CongruenceSubgroup.Gamma0_le_Gamma0_of_dvd hMN)) (e2Form M b))).coeff n
        = (e2CoeffZ b n : ℂ) / 48 := fun _ hn ↦ e2Form_coeff hMb (hn.trans hM8)
    have hH_c : ∀ n ≤ M, (qExpansion 1 (TauCeti.ModularForm.levelRaise 2
        (TauCeti.Gamma0_map_le_conjAct_scaleGL_of_dvd h2MN) (e2Form M c))).coeff n =
        ((if 2 ∣ n then e2CoeffZ c (n / 2) else 0 : ℤ) : ℂ) / 48 := fun n hn ↦ by
      rw [TauCeti.ModularForm.qExpansion_levelRaise_coeff
          (TauCeti.one_mem_strictPeriods_Gamma0_map M),
        e2Form_coeff hMc ((Nat.div_le_self n 2).trans (hn.trans hM8))]; split_ifs <;> simp
    rw [qExp_conv_Z (fun _ h ↦ e2Form_coeff hNa (h.trans hM8))
          (fun _ h ↦ e2Form_coeff hNa (h.trans hM8)) hi, qExp_conv_Z hG_c hH_c hi, hq i hi]
  refine eq_of_pow_eq_of_tendsto_Z (e2Form N a) s (p := 2) (m := m) (D := 48) (by decide)
    (by norm_num) (fun w ↦ ?_) (by rw [etaQOrder24_def, hS]; exact hord)
    (fun _ h ↦ e2Form_coeff hNa (h.trans (by decide))) hm z
  have hw := congrFun (congrArg DFunLike.coe hMF) w
  change e2Form N a w * e2Form N a w =
    e2Form M b w * TauCeti.ModularForm.levelRaise 2 _ (e2Form M c) w at hw
  rw [TauCeti.ModularForm.levelRaise_apply, ← scaleUHP_def 2 (by decide), hG w, hH _,
    show etaQuotient M r₁ w = etaQuotient M r₁ (scaleUHP 1 (by decide) w) by rw [scaleUHP_one],
    etaQuotient_scale_dvd (by decide) hM (NeZero.pos N) (by simpa using hMN),
    etaQuotient_scale_dvd (by decide) hM (NeZero.pos N) h2MN, etaQuotient_mul_eq] at hw
  rw [sq, hw, etaQuotient_pow_eq]
  refine etaQuotient_div_congr hS (fun t ht ↦ ?_) w
  have h2 : (2 ∣ t ∧ t / 2 ∣ M) ↔ 2 ∣ t := ⟨And.left, fun ⟨k, hk⟩ ↦ ⟨⟨k, hk⟩, by
    rw [hk, Nat.mul_div_cancel_left k (by decide)]
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
      (by rw [← hk, h2M]; exact Nat.dvd_of_mem_divisors (hS ▸ ht))⟩⟩
  simpa [h2] using he t ht

/-! ### Weight-4 level-2 identities -/

/-- Level-2 weight-4 Eisenstein form `E_4(z) - E_4(2z)`. -/
noncomputable def etaW4_1MF : ModularForm ((Gamma0 2).map (mapGL ℝ)) 4 := e4Form 2 (1, -1, 0)
theorem etaW4_1MF_apply (z : ℍ) :
    etaW4_1MF z = eisensteinSeries 4 z - eisensteinSeries 4 (scaleUHP 2 (by decide) z) := by
  rw [etaW4_1MF, e4Form_apply]; norm_num; ring
theorem etaW4_1MF_mem_eisensteinSpace : etaW4_1MF ∈ eisensteinSpace 4 2 := e4Form_mem _

/-- Level-2 weight-4 Eisenstein form `-16 E_4(z) + 256 E_4(2z)`. -/
noncomputable def etaW4_4MF : ModularForm ((Gamma0 2).map (mapGL ℝ)) 4 := e4Form 2 (-16, 256, 0)
theorem etaW4_4MF_apply (z : ℍ) : etaW4_4MF z =
    (-16) * eisensteinSeries 4 z + 256 * eisensteinSeries 4 (scaleUHP 2 (by decide) z) := by
  rw [etaW4_4MF, e4Form_apply]; norm_num
theorem etaW4_4MF_mem_eisensteinSpace : etaW4_4MF ∈ eisensteinSpace 4 2 := e4Form_mem _

/-- Explicit weight-4 level-2 identity `E_4(z) - E_4(2z) = η(2z)^16 / η(z)^8`. -/
theorem etaW4_1MF_eq_etaQuotient (z : ℍ) : etaW4_1MF z = etaQuotient 2 (etaExp2 (-8) 16) z := by
  refine eq_of_pow_eq_of_tendsto_Z etaW4_1MF (etaExp2 (-8) 16) (p := 3) (m := 1) (D := 240)
    (by decide) (by norm_num) (fun w ↦ ?_) (by rw [etaQOrder24_def, divs_2]; decide)
    (fun _ h ↦ e4Form_coeff (by decide) (h.trans (by decide))) (by decide) z
  have h1 : etaW4_1MF w * (etaW4_4MF w * etaW4_4MF w) = ModularForm.eta (w : ℂ) ^ 24 := by
    simpa [etaW4_1MF, etaW4_4MF] using wt4_triple_eval (d := 1) (a := (1, -1, 0))
      (b := (-16, 256, 0)) (c := (-16, 256, 0)) (by decide) (by decide) (by decide) w
  have h2 : etaW4_1MF w * (etaW4_1MF w * etaW4_4MF w) = ModularForm.eta (2 * (w : ℂ)) ^ 24 := by
    simpa [etaW4_1MF, etaW4_4MF] using wt4_triple_eval (d := 2) (a := (1, -1, 0))
      (b := (1, -1, 0)) (c := (-16, 256, 0)) (by decide) (by decide) (by decide) w
  have he1 : ModularForm.eta (w : ℂ) ≠ 0 := ModularForm.eta_ne_zero w.im_pos
  have h4ne : etaW4_4MF w ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, mul_zero] at h1; exact pow_ne_zero 24 he1 h1.symm
  have hcube : etaW4_1MF w ^ 3 * ModularForm.eta (w : ℂ) ^ 24 =
      (ModularForm.eta (2 * (w : ℂ)) ^ 24) ^ 2 :=
    mul_left_cancel₀ (pow_ne_zero 2 h4ne) (by rw [← h1, ← congrArg (· ^ 2) h2]; ring)
  rw [etaQuotient_two_eq, mul_pow,
    show (ModularForm.eta (w : ℂ) ^ (-8 : ℤ)) ^ (3 : ℕ) = (ModularForm.eta (w : ℂ) ^ 24)⁻¹ by
      rw [← zpow_natCast, ← _root_.zpow_mul]; norm_num,
    show (ModularForm.eta (2 * (w : ℂ)) ^ (16 : ℤ)) ^ (3 : ℕ) =
      (ModularForm.eta (2 * (w : ℂ)) ^ 24) ^ 2 by
      rw [← zpow_natCast, ← _root_.zpow_mul, ← pow_mul]; norm_cast,
    mul_comm (ModularForm.eta (w : ℂ) ^ 24)⁻¹]
  exact (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero 24 he1)).mpr hcube

/-- Explicit weight-4 level-2 identity `-16 E_4(z) + 256 E_4(2z) = η(z)^16 / η(2z)^8`. -/
theorem etaW4_4MF_eq_etaQuotient (z : ℍ) : etaW4_4MF z = etaQuotient 2 (etaExp2 16 (-8)) z := by
  have h2 : etaW4_1MF z * (etaW4_1MF z * etaW4_4MF z) = etaQuotient 2 (etaExp2 0 24) z := by
    have h := wt4_triple_eval (d := 2) (a := (1, -1, 0)) (b := (1, -1, 0)) (c := (-16, 256, 0))
      (by decide) (by decide) (by decide) z
    rw [etaQuotient_two_eq, zpow_zero, one_mul]; simpa [etaW4_1MF, etaW4_4MF] using h
  rw [etaW4_1MF_eq_etaQuotient] at h2
  have hprod : etaQuotient 2 (etaExp2 (-8) 16) z *
      (etaQuotient 2 (etaExp2 (-8) 16) z * etaQuotient 2 (etaExp2 16 (-8)) z) =
      etaQuotient 2 (etaExp2 0 24) z := by
    rw [etaQuotient_mul_eq, etaQuotient_mul_eq]; exact etaQuotient_div_congr divs_2 (by decide) z
  apply mul_left_cancel₀ (mul_ne_zero (etaQuotient_ne_zero 2 (etaExp2 (-8) 16) z)
    (etaQuotient_ne_zero 2 (etaExp2 (-8) 16) z))
  rw [mul_assoc, h2, ← hprod, mul_assoc]

/-! ### Level-4 weight-2 and remaining weight-4 identities -/

/-- Level-4 weight-2 Eisenstein form `-8 E_2(z) + 48 E_2(2z) - 64 E_2(4z)`. -/
noncomputable def etaW2_1MF : ModularForm ((Gamma0 4).map (mapGL ℝ)) 2 := e2Form 4 (-48, 32, 0, 0)
theorem etaW2_1MF_apply (z : ℍ) : etaW2_1MF z = (-8) * eisensteinSeries 2 z +
    48 * eisensteinSeries 2 (scaleUHP 2 (by decide) z) -
    64 * eisensteinSeries 2 (scaleUHP 4 (by decide) z) := by
  rw [etaW2_1MF, e2Form_apply]; norm_num; ring
theorem etaW2_1MF_mem_eisensteinSpace : etaW2_1MF ∈ eisensteinSpace 2 4 := e2Form_mem _
theorem etaW2_1MF_eq_etaQuotient (z : ℍ) : etaW2_1MF z = etaQuotient 4 (etaExp4 8 (-4) 0) z :=
  sq_e4_2 (d := 1) (m := 0) etaW4_4MF_eq_etaQuotient (by decide) (by decide) z

/-- Level-4 weight-2 Eisenstein form `E_2(z) - 3 E_2(2z) + 2 E_2(4z)`. -/
noncomputable def etaW2_2MF : ModularForm ((Gamma0 4).map (mapGL ℝ)) 2 := e2Form 4 (3, -1, 0, 0)
theorem etaW2_2MF_apply (z : ℍ) : etaW2_2MF z = eisensteinSeries 2 z -
    3 * eisensteinSeries 2 (scaleUHP 2 (by decide) z) +
    2 * eisensteinSeries 2 (scaleUHP 4 (by decide) z) := by
  rw [etaW2_2MF, e2Form_apply]; norm_num; ring
theorem etaW2_2MF_mem_eisensteinSpace : etaW2_2MF ∈ eisensteinSpace 2 4 := e2Form_mem _
theorem etaW2_2MF_eq_etaQuotient (z : ℍ) : etaW2_2MF z = etaQuotient 4 (etaExp4 0 (-4) 8) z :=
  sq_e4_2 (d := 2) (m := 1) etaW4_1MF_eq_etaQuotient (by decide) (by decide) z

/-- Level-4 weight-2 Eisenstein form `8 E_2(z) - 32 E_2(4z)`. -/
noncomputable def etaW2_3MF : ModularForm ((Gamma0 4).map (mapGL ℝ)) 2 := e2Form 4 (0, 16, 0, 0)
theorem etaW2_3MF_apply (z : ℍ) : etaW2_3MF z =
    8 * eisensteinSeries 2 z - 32 * eisensteinSeries 2 (scaleUHP 4 (by decide) z) := by
  rw [etaW2_3MF, e2Form_apply]; norm_num; ring
theorem etaW2_3MF_mem_eisensteinSpace : etaW2_3MF ∈ eisensteinSpace 2 4 := e2Form_mem _
theorem etaW2_3MF_eq_etaQuotient (z : ℍ) : etaW2_3MF z = etaQuotient 4 (etaExp4 (-8) 20 (-8)) z :=
  div_e4_2 (d := 2) (B := 2) divs_4 (sturm_pow2 (m := 2) (by decide) (by decide))
    etaW2_1MF_eq_etaQuotient etaW4_4MF_eq_etaQuotient (by decide) (by decide) z

/-- Level-4 weight-4 Eisenstein form `16 E_4(z) - 32 E_4(2z) + 256 E_4(4z)`. -/
noncomputable def etaW4_2MF : ModularForm ((Gamma0 4).map (mapGL ℝ)) 4 := e4Form 4 (16, -32, 256)
theorem etaW4_2MF_apply (z : ℍ) : etaW4_2MF z = 16 * eisensteinSeries 4 z -
    32 * eisensteinSeries 4 (scaleUHP 2 (by decide) z) +
    256 * eisensteinSeries 4 (scaleUHP 4 (by decide) z) := by
  rw [etaW4_2MF, e4Form_apply]; norm_num; ring
theorem etaW4_2MF_mem_eisensteinSpace : etaW4_2MF ∈ eisensteinSpace 4 4 := e4Form_mem _
theorem etaW4_2MF_eq_etaQuotient (z : ℍ) :
    etaW4_2MF z = etaQuotient 4 (etaExp4 (-16) 40 (-16)) z :=
  mul_wt2_4 etaW2_3MF_eq_etaQuotient etaW2_3MF_eq_etaQuotient (by decide) (by decide) z

/-- Level-4 weight-4 Eisenstein form `E_4(z) - 17 E_4(2z) + 16 E_4(4z)`. -/
noncomputable def etaW4_3MF : ModularForm ((Gamma0 4).map (mapGL ℝ)) 4 := e4Form 4 (1, -17, 16)
theorem etaW4_3MF_apply (z : ℍ) : etaW4_3MF z = eisensteinSeries 4 z -
    17 * eisensteinSeries 4 (scaleUHP 2 (by decide) z) +
    16 * eisensteinSeries 4 (scaleUHP 4 (by decide) z) := by
  rw [etaW4_3MF, e4Form_apply]; norm_num; ring
theorem etaW4_3MF_mem_eisensteinSpace : etaW4_3MF ∈ eisensteinSpace 4 4 := e4Form_mem _
theorem etaW4_3MF_eq_etaQuotient (z : ℍ) : etaW4_3MF z = etaQuotient 4 (etaExp4 8 (-8) 8) z :=
  mul_wt2_4 etaW2_1MF_eq_etaQuotient etaW2_2MF_eq_etaQuotient (by decide) (by decide) z

/-! ### Level-8 weight-2 identities -/

/-- Level-8 weight-2 Eisenstein form `-4 E_2(z) + 20 E_2(2z) - 8 E_2(4z) - 32 E_2(8z)`. -/
noncomputable def etaW2_4MF : ModularForm ((Gamma0 8).map (mapGL ℝ)) 2 := e2Form 8 (-20, 4, 8, 0)
theorem etaW2_4MF_apply (z : ℍ) : etaW2_4MF z =
    (-4) * eisensteinSeries 2 z + 20 * eisensteinSeries 2 (scaleUHP 2 (by decide) z) -
    8 * eisensteinSeries 2 (scaleUHP 4 (by decide) z) -
    32 * eisensteinSeries 2 (scaleUHP 8 (by decide) z) := by
  rw [etaW2_4MF, e2Form_apply]; norm_num; ring
theorem etaW2_4MF_mem_eisensteinSpace : etaW2_4MF ∈ eisensteinSpace 2 8 := e2Form_mem _
theorem etaW2_4MF_eq_etaQuotient (z : ℍ) :
    etaW2_4MF z = etaQuotient 8 (etaExp8 4 (-6) 10 (-4)) z :=
  sq_chain (m := 0) divs_8 (sturm_pow2 (m := 3) (by decide) (by decide))
    etaW2_1MF_eq_etaQuotient etaW2_3MF_eq_etaQuotient (by decide) (by decide) z

/-- Level-8 weight-2 Eisenstein form `E_2(z) + E_2(2z) - 10 E_2(4z) + 8 E_2(8z)`. -/
noncomputable def etaW2_5MF : ModularForm ((Gamma0 8).map (mapGL ℝ)) 2 := e2Form 8 (-1, 5, -2, 0)
theorem etaW2_5MF_apply (z : ℍ) : etaW2_5MF z =
    eisensteinSeries 2 z + eisensteinSeries 2 (scaleUHP 2 (by decide) z) -
    10 * eisensteinSeries 2 (scaleUHP 4 (by decide) z) +
    8 * eisensteinSeries 2 (scaleUHP 8 (by decide) z) := by
  rw [etaW2_5MF, e2Form_apply]; norm_num; ring
theorem etaW2_5MF_mem_eisensteinSpace : etaW2_5MF ∈ eisensteinSpace 2 8 := e2Form_mem _
theorem etaW2_5MF_eq_etaQuotient (z : ℍ) :
    etaW2_5MF z = etaQuotient 8 (etaExp8 (-4) 10 (-6) 4) z :=
  sq_chain (m := 1) divs_8 (sturm_pow2 (m := 3) (by decide) (by decide))
    etaW2_3MF_eq_etaQuotient etaW2_2MF_eq_etaQuotient (by decide) (by decide) z

/-- Level-8 weight-2 Eisenstein form `4 E_2(z) - 4 E_2(2z) + 8 E_2(4z) - 32 E_2(8z)`. -/
noncomputable def etaW2_6MF : ModularForm ((Gamma0 8).map (mapGL ℝ)) 2 := e2Form 8 (4, -4, 8, 0)
theorem etaW2_6MF_apply (z : ℍ) : etaW2_6MF z =
    4 * eisensteinSeries 2 z - 4 * eisensteinSeries 2 (scaleUHP 2 (by decide) z) +
    8 * eisensteinSeries 2 (scaleUHP 4 (by decide) z) -
    32 * eisensteinSeries 2 (scaleUHP 8 (by decide) z) := by
  rw [etaW2_6MF, e2Form_apply]; norm_num; ring
theorem etaW2_6MF_mem_eisensteinSpace : etaW2_6MF ∈ eisensteinSpace 2 8 := e2Form_mem _
theorem etaW2_6MF_eq_etaQuotient (z : ℍ) :
    etaW2_6MF z = etaQuotient 8 (etaExp8 (-4) 6 6 (-4)) z :=
  div_e4_2 (d := 4) (B := 4) divs_8 (sturm_pow2 (m := 3) (by decide) (by decide))
    etaW2_4MF_eq_etaQuotient etaW4_4MF_eq_etaQuotient (by decide) (by decide) z

/-- Level-8 weight-2 Eisenstein form `E_2(z) - 7 E_2(2z) + 14 E_2(4z) - 8 E_2(8z)`. -/
noncomputable def etaW2_7MF : ModularForm ((Gamma0 8).map (mapGL ℝ)) 2 := e2Form 8 (7, -7, 2, 0)
theorem etaW2_7MF_apply (z : ℍ) : etaW2_7MF z =
    eisensteinSeries 2 z - 7 * eisensteinSeries 2 (scaleUHP 2 (by decide) z) +
    14 * eisensteinSeries 2 (scaleUHP 4 (by decide) z) -
    8 * eisensteinSeries 2 (scaleUHP 8 (by decide) z) := by
  rw [etaW2_7MF, e2Form_apply]; norm_num; ring
theorem etaW2_7MF_mem_eisensteinSpace : etaW2_7MF ∈ eisensteinSpace 2 8 := e2Form_mem _
theorem etaW2_7MF_eq_etaQuotient (z : ℍ) :
    etaW2_7MF z = etaQuotient 8 (etaExp8 4 (-2) (-2) 4) z :=
  sq_chain (m := 1) divs_8 (sturm_pow2 (m := 3) (by decide) (by decide))
    etaW2_1MF_eq_etaQuotient etaW2_2MF_eq_etaQuotient (by decide) (by decide) z

/-! ### Level-16 weight-2 identities -/

/-- Level-16 weight-2 form `-2 E_2(z) + 10 E_2(2z) - 8 E_2(4z) + 8 E_2(8z) - 32 E_2(16z)`. -/
noncomputable def etaW2_9MF : ModularForm ((Gamma0 16).map (mapGL ℝ)) 2 := e2Form 16 (-10, 4, -2, 4)
theorem etaW2_9MF_apply (z : ℍ) : etaW2_9MF z =
    (-2) * eisensteinSeries 2 z + 10 * eisensteinSeries 2 (scaleUHP 2 (by decide) z) -
    8 * eisensteinSeries 2 (scaleUHP 4 (by decide) z) +
    8 * eisensteinSeries 2 (scaleUHP 8 (by decide) z) -
    32 * eisensteinSeries 2 (scaleUHP 16 (by decide) z) := by
  rw [etaW2_9MF, e2Form_apply]; norm_num; ring
theorem etaW2_9MF_mem_eisensteinSpace : etaW2_9MF ∈ eisensteinSpace 2 16 := e2Form_mem _
theorem etaW2_9MF_eq_etaQuotient (z : ℍ) :
    etaW2_9MF z = etaQuotient 16 (etaExp16 2 (-5) 8 1 (-2)) z :=
  sq_chain (m := 0) divs_16 (sturm_pow2 (m := 4) (by decide) (by decide))
    etaW2_4MF_eq_etaQuotient etaW2_6MF_eq_etaQuotient (by decide) (by decide) z

/-- Level-16 weight-2 form `E_2(z) - E_2(2z) + 4 E_2(4z) - 20 E_2(8z) + 16 E_2(16z)`. -/
noncomputable def etaW2_10MF : ModularForm ((Gamma0 16).map (mapGL ℝ)) 2 := e2Form 16 (1, -2, 5, -2)
theorem etaW2_10MF_apply (z : ℍ) : etaW2_10MF z =
    eisensteinSeries 2 z - eisensteinSeries 2 (scaleUHP 2 (by decide) z) +
    4 * eisensteinSeries 2 (scaleUHP 4 (by decide) z) -
    20 * eisensteinSeries 2 (scaleUHP 8 (by decide) z) +
    16 * eisensteinSeries 2 (scaleUHP 16 (by decide) z) := by
  rw [etaW2_10MF, e2Form_apply]; norm_num; ring
theorem etaW2_10MF_mem_eisensteinSpace : etaW2_10MF ∈ eisensteinSpace 2 16 := e2Form_mem _
theorem etaW2_10MF_eq_etaQuotient (z : ℍ) :
    etaW2_10MF z = etaQuotient 16 (etaExp16 (-2) 1 8 (-5) 2) z :=
  sq_chain (m := 1) divs_16 (sturm_pow2 (m := 4) (by decide) (by decide))
    etaW2_6MF_eq_etaQuotient etaW2_5MF_eq_etaQuotient (by decide) (by decide) z

/-- Level-16 weight-2 form `2 E_2(z) - 2 E_2(2z) + 8 E_2(8z) - 32 E_2(16z)`. -/
noncomputable def etaW2_11MF : ModularForm ((Gamma0 16).map (mapGL ℝ)) 2 := e2Form 16 (2, 0, -2, 4)
theorem etaW2_11MF_apply (z : ℍ) : etaW2_11MF z =
    2 * eisensteinSeries 2 z - 2 * eisensteinSeries 2 (scaleUHP 2 (by decide) z) +
    8 * eisensteinSeries 2 (scaleUHP 8 (by decide) z) -
    32 * eisensteinSeries 2 (scaleUHP 16 (by decide) z) := by
  rw [etaW2_11MF, e2Form_apply]; norm_num; ring
theorem etaW2_11MF_mem_eisensteinSpace : etaW2_11MF ∈ eisensteinSpace 2 16 := e2Form_mem _
theorem etaW2_11MF_eq_etaQuotient (z : ℍ) :
    etaW2_11MF z = etaQuotient 16 (etaExp16 (-2) 1 6 1 (-2)) z :=
  sq_chain (m := 0) divs_16 (sturm_pow2 (m := 4) (by decide) (by decide))
    etaW2_6MF_eq_etaQuotient etaW2_6MF_eq_etaQuotient (by decide) (by decide) z

/-- Level-16 weight-2 form `E_2(z) - 5 E_2(2z) + 20 E_2(8z) - 16 E_2(16z)`. -/
noncomputable def etaW2_12MF : ModularForm ((Gamma0 16).map (mapGL ℝ)) 2 := e2Form 16 (5, 0, -5, 2)
theorem etaW2_12MF_apply (z : ℍ) : etaW2_12MF z =
    eisensteinSeries 2 z - 5 * eisensteinSeries 2 (scaleUHP 2 (by decide) z) +
    20 * eisensteinSeries 2 (scaleUHP 8 (by decide) z) -
    16 * eisensteinSeries 2 (scaleUHP 16 (by decide) z) := by
  rw [etaW2_12MF, e2Form_apply]; norm_num; ring
theorem etaW2_12MF_mem_eisensteinSpace : etaW2_12MF ∈ eisensteinSpace 2 16 := e2Form_mem _
theorem etaW2_12MF_eq_etaQuotient (z : ℍ) :
    etaW2_12MF z = etaQuotient 16 (etaExp16 2 (-5) 10 (-5) 2) z :=
  sq_chain (m := 1) divs_16 (sturm_pow2 (m := 4) (by decide) (by decide))
    etaW2_4MF_eq_etaQuotient etaW2_5MF_eq_etaQuotient (by decide) (by decide) z

/-! ### Erratum witness for `η^8(z) / η^4(z)` -/

/-- The eta quotient `η(z)^8 / η(z)^4 = η(z)^4` is never a weight-2 Eisenstein modular form on
`Γ₀(p^m)` for any prime `p` and `m : ℕ` (its leading `q`-order at `∞` is `4 / 24 ∉ ℤ`). -/
theorem eta_pow_four_not_mem_eisensteinSpace {p : ℕ} (hp : p.Prime) (m : ℕ)
    (f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) 2) :
    ¬ (f ∈ eisensteinSpace 2 (p ^ m) ∧
      ∀ z : ℍ, f z = ModularForm.eta (z : ℂ) ^ 8 / ModularForm.eta (z : ℂ) ^ 4) := by
  rintro ⟨_, hf⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have h1mem : 1 ∈ (p ^ m).divisors := Nat.one_mem_divisors.mpr (NeZero.ne (p ^ m))
  let r : ℕ → ℤ := fun t ↦ if t = 1 then 4 else 0
  have hf_eta : ∀ z : ℍ, f z = (1 : ℂ) * etaQuotient (p ^ m) r z := fun z ↦ by
    rw [hf z, one_mul, etaQuotient_def, Finset.prod_eq_single 1 (fun _ _ h ↦ by simp [r, h])
      (fun h ↦ absurd h1mem h)]
    have hne : ModularForm.eta (z : ℂ) ≠ 0 := ModularForm.eta_ne_zero z.im_pos
    simp only [Nat.cast_one, one_mul, r, ite_true]; field_simp [hne]
  have hdvd := etaQuotient_dvd_twentyFour_etaQOrder24 f one_ne_zero hf_eta
  have hord : etaQOrder24 (p ^ m) r = 4 := by
    rw [etaQOrder24_def, Finset.sum_eq_single 1 (fun _ _ h ↦ by simp [r, h])
      (fun h ↦ absurd h1mem h)]; simp [r]
  rw [hord] at hdvd; norm_num at hdvd

end Papers.arxiv_2306_10218
