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

public import Papers.arxiv_2306_10218.EtaCandidateElim
public import Papers.arxiv_2306_10218.EtaIdentitiesPwr2
public import Papers.arxiv_2306_10218.EtaIdentityNine
public import Papers.arxiv_2306_10218.SecondDerivativeCore

/-! # Classification of Eisenstein Eta Quotients and First-Derivative Eta Quotients
Corollaries 1.4 and 1.5 of Akbary–Aygin, prime-power
scaling/level descent, [AT19, Lem. 2.1], errata counterexamples. Standard Lean axioms only. -/

public section
open scoped ArithmeticFunction.sigma MatrixGroups ModularForm Manifold Pointwise Topology
open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open Finset hiding coe_vadd
open Function.Periodic (qParam)
open Nat (pos_of_mem_divisors dvd_of_mem_divisors mem_divisors divisors_prime_pow
  mul_div_cancel_left one_mem_divisors)
open TauCeti (one_mem_strictPeriods_Gamma0_map qExpansionOrderAtCusp
  Gamma0_map_le_conjAct_scaleGL_of_dvd)
open TauCeti.ModularForm (CuspTranslationOrbit orderAtCuspTranslationOrbit levelRaise
  levelRaise_apply qExpansionOrderAtCusp_nat_mul_of_mem_strictPeriods)
namespace Papers.arxiv_2306_10218
/-! ### 1. `q`-expansion uniqueness, scaling descent, and level descent -/

private def scaleExp {α : Type*} [Zero α] (d M : ℕ) (r : ℕ → α) (u : ℕ) : α :=
  if d ∣ u ∧ u / d ∣ M then r (u / d) else 0
private lemma scaleExp_mul {α : Type*} [Zero α] {d M t : ℕ} (hd : 0 < d) (ht : t ∈ M.divisors)
    (r : ℕ → α) : scaleExp d M r (d * t) = r t := by
  simp [scaleExp, mul_div_cancel_left t hd, dvd_of_mem_divisors ht]
private lemma scaleExp_not_mem {α : Type*} [Zero α] {d M u : ℕ} (hd : 0 < d) (hM : 0 < M)
    (hn : u ∉ M.divisors.image (d * ·)) (r : ℕ → α) : scaleExp d M r u = 0 :=
  ite_eq_right_iff.mpr fun ⟨⟨k, hk⟩, hkd⟩ ↦ False.elim <| hn <| mem_image.mpr
    ⟨k, mem_divisors.mpr ⟨by rwa [hk, mul_div_cancel_left k hd] at hkd, hM.ne'⟩, hk.symm⟩
private lemma image_mul_divisors_sub {d M N : ℕ} (hN : 0 < N) (hdM : d * M ∣ N) :
    M.divisors.image (d * ·) ⊆ N.divisors := image_subset_iff.mpr fun _ ht ↦
  mem_divisors.mpr ⟨(Nat.mul_dvd_mul_left d (dvd_of_mem_divisors ht)).trans hdM, hN.ne'⟩
private lemma sum_attach_eis {k N : ℕ} (α : ℕ → ℂ) (z : ℍ) : (∑ u ∈ N.divisors.attach, α u.1 *
    eisensteinSeries k (scaleUHP u.1 (pos_of_mem_divisors u.2) z)) = ∑ u ∈ N.divisors,
    α u * if hu : 0 < u then eisensteinSeries k (scaleUHP u hu z) else 0 := by
  rw [← sum_attach N.divisors]; exact sum_congr rfl fun u _ ↦ by simp [pos_of_mem_divisors u.2]
private lemma hasSum_qParam_eq_zero {c : ℕ → ℂ}
    (h : ∀ z : ℍ, HasSum (fun n : ℕ ↦ c n * qParam 1 z ^ n) 0) (n : ℕ) : c n = 0 :=
  let h0 : ModularForm ((Gamma0 1).map (mapGL ℝ)) 2 := 0
  have hp := one_mem_strictPeriods_Gamma0_map 1
  (ModularFormClass.qExpansion_coeff_unique one_pos hp (f := h0) (fun τ ↦ by
    simpa [h0, smul_eq_mul] using h τ) n).trans
    (ModularFormClass.qExpansion_coeff_unique one_pos hp (f := h0) (c := fun _ ↦ 0)
      (fun _ ↦ by simp [h0]) n).symm
private lemma hasSum_eisensteinSeries_sum {k N : ℕ} (hk : Even k) (hk2 : 2 ≤ k) (c : ℕ → ℂ)
    (z : ℍ) : HasSum (fun n ↦ (∑ d ∈ N.divisors,
      if d ∣ n then c d * (eisensteinSeriesCoeff k (n / d) : ℂ) else 0) * qParam 1 z ^ n)
      (∑ d ∈ N.divisors.attach,
        c d.1 * eisensteinSeries k (scaleUHP d.1 (pos_of_mem_divisors d.2) z)) := by
  refine (hasSum_sum fun d _ ↦ ?_).congr_fun fun n ↦ by rw [← sum_mul, sum_attach (f := fun d ↦
    if d ∣ n then c d * (eisensteinSeriesCoeff k (n / d) : ℂ) else 0)]
  have hd := pos_of_mem_divisors d.2
  refine (Function.Injective.hasSum_iff (mul_right_injective₀ hd.ne') fun n hn ↦ by
    simp [show ¬ d.1 ∣ n from fun ⟨j, hj⟩ ↦ hn ⟨j, hj.symm⟩]).mp
    (((hasSum_eisensteinSeries hk hk2 (scaleUHP d.1 hd z)).const_smul (c d.1)).congr_fun fun m ↦ ?_)
  simp only [Function.comp_apply, dvd_mul_right d.1 m, ite_true, mul_div_cancel_left m hd,
    smul_eq_mul, mul_assoc, show qParam 1 (scaleUHP d.1 hd z : ℂ) ^ m = qParam 1 (z : ℂ) ^ (d.1 * m)
      by simp only [qParam, ofReal_one, div_one, coe_scaleUHP, ← exp_nat_mul]; congr 1
         push_cast; ring]
private lemma eisensteinSeries_linIndep {k N : ℕ} (hk : Even k) (hk2 : 2 ≤ k) (c : ℕ → ℂ)
    (h : ∀ z : ℍ, ∑ d ∈ N.divisors.attach,
      c d.1 * eisensteinSeries k (scaleUHP d.1 (pos_of_mem_divisors d.2) z) = 0)
    {d : ℕ} (hd : d ∈ N.divisors) : c d = 0 := by
  have hcoeff := hasSum_qParam_eq_zero fun z ↦ h z ▸ hasSum_eisensteinSeries_sum hk hk2 c z
  induction d using Nat.strong_induction_on with | ind d ih =>
    have hdpos := pos_of_mem_divisors hd; have hc := hcoeff d
    rw [sum_eq_single d (fun u hu hud ↦ if hlt : u < d then by simp [ih u hlt hu] else by
      simp [show ¬ u ∣ d from fun h ↦ hlt (lt_of_le_of_ne (Nat.le_of_dvd hdpos h) hud)])
      (fun hn ↦ absurd hd hn)] at hc; simp only [dvd_rfl, ite_true, Nat.div_self hdpos] at hc
    exact (mul_eq_zero.mp hc).resolve_right (by
      exact_mod_cast eisensteinSeriesCoeff_ne_zero hk hk2 1)
private lemma etaQuotient_logDeriv_unique {N : ℕ} {a b : ℕ → ℤ} {q : ℂ}
    (h : ∀ z : ℍ, ramanujanDeriv (etaQuotient N a) z / etaQuotient N a z =
      q * (ramanujanDeriv (etaQuotient N b) z / etaQuotient N b z)) {d : ℕ} (hd : d ∈ N.divisors) :
    (a d : ℂ) = q * (b d : ℂ) := by
  have hz := eisensteinSeries_linIndep even_two le_rfl
    (fun u ↦ (u : ℂ) * ((a u : ℂ) - q * (b u : ℂ))) (fun z ↦ by
      have hD := h z; rw [ramanujanDeriv_etaQuotient_div, ramanujanDeriv_etaQuotient_div,
        mul_neg, neg_inj, mul_sum, ← sub_eq_zero, ← sum_sub_distrib] at hD
      exact hD ▸ sum_congr rfl fun _ _ ↦ by ring) hd
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (by
    exact_mod_cast (pos_of_mem_divisors hd).ne'))
private lemma etaQuotient_mul_eq (N : ℕ) (r s : ℕ → ℤ) (z : ℍ) :
    etaQuotient N r z * etaQuotient N s z = etaQuotient N (fun t ↦ r t + s t) z := by
  rw [etaQuotient_def, etaQuotient_def, etaQuotient_def, ← prod_mul_distrib]
  exact prod_congr rfl fun t ht ↦ (zpow_add₀ (coe_scaleUHP t (pos_of_mem_divisors ht) z ▸
    ModularForm.eta_ne_zero (scaleUHP t (pos_of_mem_divisors ht) z).im_pos) _ _).symm
private lemma etaQuotient_zpow_eq (N : ℕ) (r : ℕ → ℤ) (ℓ : ℤ) (z : ℍ) :
    etaQuotient N r z ^ ℓ = etaQuotient N (fun t ↦ ℓ * r t) z := by
  rw [etaQuotient_def, etaQuotient_def, ← prod_zpow]
  exact prod_congr rfl fun t _ ↦ by rw [← _root_.zpow_mul, mul_comm (r t)]
private lemma etaQuotient_div_congr_eq {N : ℕ} {r s : ℕ → ℤ} {S : Finset ℕ} (hS : N.divisors = S)
    (h : ∀ t ∈ S, r t = s t) (z : ℍ) : etaQuotient N r z = etaQuotient N s z :=
  by rw [etaQuotient_def, etaQuotient_def]; exact prod_congr rfl fun t ht ↦ by rw [h t (hS ▸ ht)]
private lemma etaQuotient_div_sub_eq {N : ℕ} {a b : ℕ → ℤ} {c₀ : ℂ} (z : ℍ) :
    c₀ * etaQuotient N b z / etaQuotient N a z = c₀ * etaQuotient N (fun t ↦ b t - a t) z :=
  (div_eq_iff (etaQuotient_ne_zero N a z)).mpr <| by
    rw [mul_assoc, etaQuotient_mul_eq]
    exact congrArg (c₀ * ·) (etaQuotient_div_congr_eq rfl (fun _ _ ↦ by omega) z)
private lemma etaQuotient_scale_dvd {d M N : ℕ} (hd : 0 < d) (hM : 0 < M) (hN : 0 < N)
    (hdM : d * M ∣ N) (r : ℕ → ℤ) (z : ℍ) :
    etaQuotient M r (scaleUHP d hd z) = etaQuotient N (scaleExp d M r) z := by
  rw [etaQuotient_def, etaQuotient_def, ← prod_subset (image_mul_divisors_sub hN hdM)
      fun _ _ hn ↦ by simp [scaleExp_not_mem hd hM hn],
    prod_image fun _ _ _ _ ↦ Nat.eq_of_mul_eq_mul_left hd]
  exact prod_congr rfl fun t ht ↦ by rw [coe_scaleUHP, scaleExp_mul hd ht]; push_cast; ring_nf
private lemma etaQuotient_eq_scale_zpow_exp {M N t : ℕ} (hM : 0 < M) (hN : 0 < N) (ht : 0 < t)
    (hdvd : t * M ∣ N) {a b : ℕ → ℤ} {ℓ : ℤ}
    (h : ∀ z : ℍ, etaQuotient N a z = etaQuotient M b (scaleUHP t ht z) ^ ℓ)
    {u : ℕ} (hu : u ∈ N.divisors) : a u = ℓ * scaleExp t M b u := by
  simpa only [one_mul, Int.cast_inj] using etaQuotient_logDeriv_unique (a := a)
    (b := fun v ↦ ℓ * scaleExp t M b v) (q := 1) (fun z ↦ by
      rw [one_mul, show etaQuotient N a = etaQuotient N (fun v ↦ ℓ * scaleExp t M b v) from
        funext fun w ↦ by rw [h w, etaQuotient_scale_dvd ht hM hN hdvd, etaQuotient_zpow_eq]]) hu

/-- Scaling descent for prime-power eta quotients (`1`-periodic `g` with `g(p^s z) = c₀ η_r(z)`). -/
theorem etaQuotient_scale_descent_prime_pow {p : ℕ} (hp : p.Prime) {s m : ℕ} (hsm : s ≤ m)
    {g : ℍ → ℂ} {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ} (hper : ∀ z : ℍ, g ((1 : ℝ) +ᵥ z) = g z)
    (hfeq : ∀ z : ℍ, g (scaleUHP (p ^ s) (pow_pos hp.pos s) z) = c₀ * etaQuotient (p ^ m) r z) :
    (∀ j < s, r (p ^ j) = 0) ∧
      ∀ z : ℍ, g z = c₀ * etaQuotient (p ^ (m - s)) (fun u ↦ r (p ^ s * u)) z := by
  let f := etaQuotient (p ^ m) r; let t := p ^ s; have ht : 0 < t := pow_pos hp.pos s
  let a : ℝ := 1 / (t : ℝ); have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hf_per (z : ℍ) : f (a +ᵥ z) = f z := mul_left_cancel₀ hc₀ <| by
    rw [← hfeq, ← hfeq, show scaleUHP t ht (a +ᵥ z) = (1 : ℝ) +ᵥ scaleUHP t ht z from
      UpperHalfPlane.ext (by simp only [coe_scaleUHP, coe_vadd, a]; push_cast; field_simp [htC]),
      hper]
  let c (n : ℕ) : ℂ := -∑ d ∈ (p ^ m).divisors,
    if d ∣ n then ((d : ℂ) * (r d : ℂ)) * (eisensteinSeriesCoeff 2 (n / d) : ℂ) else 0
  have hF_sum (z : ℍ) : HasSum (fun n ↦ c n * qParam 1 z ^ n) (ramanujanDeriv f z / f z) :=
    (ramanujanDeriv_etaQuotient_div (p ^ m) r z).symm ▸
      ((hasSum_eisensteinSeries_sum (N := p ^ m) even_two le_rfl (fun d ↦ (d : ℂ) * (r d : ℂ))
        z).neg).congr_fun fun _ ↦ by simp only [c, neg_mul]
  have hcoeff_zero (n : ℕ) (hnd : ¬ t ∣ n) : c n = 0 := by
    have hdiff := hasSum_qParam_eq_zero
      (c := fun k ↦ c k * (1 - exp (2 * Real.pi * Complex.I * (k : ℂ) / (t : ℂ)))) (fun z ↦ by
        have hloc : (f ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)] fun u ↦ (f ∘ ofComplex) ((a : ℂ) + u) :=
          Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos) fun u hu ↦ by
            simp only [Function.comp_apply, show ofComplex ((a : ℂ) + u) = a +ᵥ ofComplex u from
              UpperHalfPlane.ext (by rw [coe_vadd, ofComplex_apply_of_im_pos hu,
                ofComplex_apply_of_im_pos (by simpa [add_im] using hu)]), hf_per]
        have hF_per : ramanujanDeriv f (a +ᵥ z) / f (a +ᵥ z) = ramanujanDeriv f z / f z := by
          rw [hf_per z, ramanujanDeriv_apply, ramanujanDeriv_apply,
            Derivative.normalizedDerivOfComplex, Derivative.normalizedDerivOfComplex,
            hloc.deriv_eq, coe_vadd, deriv_comp_const_add (f ∘ ofComplex) (a : ℂ) (z : ℂ)]
        have hs := (hF_sum z).sub (hF_per ▸ (hF_sum (a +ᵥ z)).congr_fun fun k ↦ by
          rw [show qParam 1 ((a +ᵥ z : ℍ) : ℂ) ^ k =
              exp (2 * Real.pi * Complex.I * (k : ℂ) / (t : ℂ)) * qParam 1 z ^ k by
            simp only [qParam, ofReal_one, div_one, a, coe_vadd, ← exp_nat_mul, ← exp_add]
            congr 1; push_cast; ring])
        rw [sub_self] at hs; exact hs.congr_fun fun _ ↦ by ring) n
    refine (mul_eq_zero.mp hdiff).resolve_right fun h1 ↦ hnd ?_
    obtain ⟨k, hk⟩ := exp_eq_one_iff.mp (sub_eq_zero.mp h1).symm; field_simp [htC] at hk
    exact Int.ofNat_dvd.mp ⟨k, by exact_mod_cast hk⟩
  have hr_zero : ∀ j < s, r (p ^ j) = 0 := fun j ↦ by
    induction j using Nat.strong_induction_on with | ind j ih =>
      intro hjs; have hc0 := hcoeff_zero (p ^ j)
        (mt (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (by omega))
      dsimp only [c] at hc0
      rw [neg_eq_zero, divisors_prime_pow hp, sum_map, sum_eq_single j (fun ℓ _ hℓj ↦ by
        simp only [Function.Embedding.coeFn_mk]; by_cases hlt : ℓ < j
        · simp [ih ℓ hlt (lt_trans hlt hjs)]
        · simp [mt (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp (by omega : ¬ ℓ ≤ j)])
        (fun hnot ↦ absurd (mem_range.mpr (by omega)) hnot)] at hc0
      simp only [Function.Embedding.coeFn_mk, dvd_rfl, ite_true, Nat.div_self (pow_pos hp.pos j),
        eisensteinSeriesCoeff_of_ne_zero one_ne_zero, show ((σ 1 1 : ℚ) : ℂ) = 1 by norm_num,
        mul_one] at hc0
      exact_mod_cast (mul_eq_zero.mp hc0).resolve_left
        (show ((p ^ j : ℕ) : ℂ) ≠ 0 by exact_mod_cast (pow_pos hp.pos j).ne')
  refine ⟨hr_zero, fun z ↦ ?_⟩
  let w : ℍ := ⟨(z : ℂ) / (t : ℂ), by simpa [div_ofReal_im] using div_pos z.im_pos (by
    exact_mod_cast ht : (0 : ℝ) < t)⟩
  rw [show z = scaleUHP t ht w from UpperHalfPlane.ext (by
      rw [coe_scaleUHP, mul_div_cancel₀ _ htC]),
    hfeq w, etaQuotient_def, etaQuotient_def, divisors_prime_pow hp, divisors_prime_pow hp,
    prod_map, prod_map, show m + 1 = s + (m - s + 1) by omega, prod_range_add,
    prod_eq_one fun j hj ↦ by simp [hr_zero j (mem_range.mp hj)], one_mul]
  exact congrArg (c₀ * ·) (prod_congr rfl fun _ _ ↦ by
    simp only [Function.Embedding.coeFn_mk, pow_add, coe_scaleUHP]; congr 2; dsimp only [t]
    push_cast; ring)

/-- Level descent for prime-power eta quotients (`g ∈ M_k(Γ₀(p^{m'}))` equal to
`c₀ η_{r'}` on `p^M`). -/
theorem etaQuotient_level_descent_prime_pow {p : ℕ} (hp : p.Prime) {m' M : ℕ} (hm' : m' ≤ M)
    {k : ℤ} (g : ModularForm ((Gamma0 (p ^ m')).map (mapGL ℝ)) k) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    {r' : ℕ → ℤ} (hgeq : ∀ z : ℍ, g z = c₀ * etaQuotient (p ^ M) r' z) :
    (∀ u, m' < u → u ≤ M → r' (p ^ u) = 0) ∧
      ∀ z : ℍ, g z = c₀ * etaQuotient (p ^ m') r' z := by
  have : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
  let gM : ModularForm ((Gamma0 (p ^ M)).map (mapGL ℝ)) k := ModularForm.restrict
    (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd (pow_dvd_pow p hm'))) g
  have hord_one : 24 * qExpansionOrderAtCusp 1 (⇑g) =
      ∑ u ∈ range (M + 1), (p ^ u : ℤ) * r' (p ^ u) := by
    have h1 := etaQuotient_orderAtCuspTranslationOrbit_one gM hc₀ hgeq
    rw [orderAtCuspTranslationOrbit_gamma0CuspOfSL2Z gM 1, etaQOrder24_def, divisors_prime_pow hp,
      sum_map, show (p ^ M / Nat.gcd (p ^ M) (((1 : SL(2, ℤ)) 1 0).natAbs ^ 2) : ℕ) = 1 by
        simp [Nat.div_self (pow_pos hp.pos M)], Nat.cast_one,
      show ((gM : ℍ → ℂ) ∣[k] (1 : SL(2, ℤ))) = (⇑g : ℍ → ℂ) by
        ext z; simp [ModularForm.SL_slash_apply, gM]] at h1
    simpa only [Function.Embedding.coeFn_mk, Nat.cast_pow] using h1
  have hrel (j : ℕ) (hmj : m' ≤ j) (hjM : j < M) :
      ∑ u ∈ range (M + 1), (((p ^ (M - min (2 * j) M + u) : ℕ) : ℤ) -
        ((p ^ (2 * min j u + M - u - min (2 * j) M) : ℕ) : ℤ)) * r' (p ^ u) = 0 := by
    let Mj : SL(2, ℤ) := sl2zUnitCusp (p ^ j : ℤ)
    have hord_j : orderAtCuspTranslationOrbit gM (gamma0CuspOfSL2Z (p ^ M) Mj) =
        ((p ^ (M - min (2 * j) M) : ℕ) : ℤ) * qExpansionOrderAtCusp 1 (⇑g) := by
      rw [orderAtCuspTranslationOrbit_gamma0CuspOfSL2Z gM Mj,
        show p ^ M / Nat.gcd (p ^ M) ((Mj 1 0).natAbs ^ 2) = p ^ (M - min (2 * j) M) by
          rw [sl2zUnitCusp_10, show (p ^ j : ℤ).natAbs ^ 2 = p ^ (2 * j) by
              rw [← Int.natCast_pow, Int.natAbs_natCast, ← pow_mul, mul_comm],
            show Nat.gcd (p ^ M) (p ^ (2 * j)) = p ^ min M (2 * j) from (le_total M (2 * j)).elim
              (fun h ↦ by rw [min_eq_left h, Nat.gcd_eq_left (pow_dvd_pow p h)])
              (fun h ↦ by rw [min_eq_right h, Nat.gcd_eq_right (pow_dvd_pow p h)]),
            Nat.pow_div (Nat.min_le_left _ _) hp.pos, min_comm],
        show ((gM : ℍ → ℂ) ∣[k] Mj) = (⇑g : ℍ → ℂ) by
          have h := g.slash_action_eq' (mapGL ℝ Mj) (Subgroup.mem_map_of_mem _ (by
            rw [mem_Gamma0_iff_dvd, sl2zUnitCusp_10]; exact_mod_cast pow_dvd_pow p hmj))
          rwa [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash] at h]
      simpa only [mul_one] using qExpansionOrderAtCusp_nat_mul_of_mem_strictPeriods (f := g)
        (m := p ^ (M - min (2 * j) M)) one_pos (one_mem_strictPeriods_Gamma0_map (p ^ m'))
    have hlig := etaQuotient_orderAtCuspTranslationOrbit_prime_pow hp gM hc₀ hgeq
      (sl2zUnitCusp_10 (p ^ j : ℤ))
    rw [hord_j, mul_left_comm, hord_one, mul_sum, ← sub_eq_zero, ← sum_sub_distrib] at hlig
    exact hlig ▸ sum_congr rfl fun _ _ ↦ by rw [pow_add]; push_cast; ring
  have hvanish : ∀ d ≤ M - m', ∀ u, M - d < u → u ≤ M → r' (p ^ u) = 0 := fun d ↦ by
    induction d with | zero => intro _ _ _ _; omega | succ d ih =>
      intro hd u hu1 hu2; by_cases heq : u = M - d
      · subst heq; let j := M - (d + 1); have hr := hrel j (by omega) (by omega)
        rw [sum_eq_single (M - d) (fun v hv _ ↦ by
          have hvM : v ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hv); by_cases hle : v ≤ j
          · rw [show 2 * min j v + M - v - min (2 * j) M = M - min (2 * j) M + v by omega,
              sub_self, zero_mul]
          · rw [ih (by omega) v (by omega) hvM, mul_zero])
          (fun hnot ↦ absurd (mem_range.mpr (by omega)) hnot)] at hr
        have := Nat.pow_lt_pow_right hp.one_lt (show 2 * min j (M - d) + M - (M - d) -
          min (2 * j) M < M - min (2 * j) M + (M - d) by omega)
        exact (mul_eq_zero.mp hr).resolve_left (by omega)
      · exact ih (by omega) u (by omega) hu2
  refine ⟨fun u _ hu2 ↦ hvanish (M - m') le_rfl u (by omega) hu2, fun z ↦ ?_⟩
  rw [hgeq z, etaQuotient_def, etaQuotient_def, divisors_prime_pow hp, divisors_prime_pow hp,
    prod_map, prod_map]; congr 1
  exact (prod_subset (range_mono (by omega : m' + 1 ≤ M + 1)) fun u hu hn ↦ by
    simp only [mem_range, not_lt, Function.Embedding.coeFn_mk] at hu hn ⊢
    rw [hvanish (M - m') le_rfl u (by omega) (by omega), zpow_zero]).symm

/-! ### 2. Canonical lists and Corollary 1.4 -/

/-- The levels of the 12 canonical weight-2 eta quotients in Corollary 1.4(1). -/
def cor14Weight2Level : Fin 12 → ℕ := ![4, 4, 4, 8, 8, 8, 8, 9, 16, 16, 16, 16]
theorem cor14Weight2Level_def :
    cor14Weight2Level = ![4, 4, 4, 8, 8, 8, 8, 9, 16, 16, 16, 16] := by rfl
/-- The 12 canonical weight-2 eta quotients in Corollary 1.4(1) (`0` repaired). -/
noncomputable def cor14Weight2List : Fin 12 → (ℍ → ℂ) :=
  ![(etaW2_1MF : ℍ → ℂ), etaW2_2MF, etaW2_3MF, etaW2_4MF, etaW2_5MF, etaW2_6MF,
    etaW2_7MF, etaNineMF, etaW2_9MF, etaW2_10MF, etaW2_11MF, etaW2_12MF]
theorem cor14Weight2List_def : cor14Weight2List =
    ![(etaW2_1MF : ℍ → ℂ), etaW2_2MF, etaW2_3MF, etaW2_4MF, etaW2_5MF, etaW2_6MF,
      etaW2_7MF, etaNineMF, etaW2_9MF, etaW2_10MF, etaW2_11MF, etaW2_12MF] := by rfl
/-- The levels of the 4 canonical weight-4 eta quotients in Corollary 1.4(2). -/
def cor14Weight4Level : Fin 4 → ℕ := ![2, 4, 4, 2]
theorem cor14Weight4Level_def : cor14Weight4Level = ![2, 4, 4, 2] := by rfl
/-- The 4 canonical weight-4 eta quotients in Corollary 1.4(2). -/
noncomputable def cor14Weight4List : Fin 4 → (ℍ → ℂ) :=
  ![(etaW4_1MF : ℍ → ℂ), etaW4_2MF, etaW4_3MF, etaW4_4MF]
theorem cor14Weight4List_def :
    cor14Weight4List = ![(etaW4_1MF : ℍ → ℂ), etaW4_2MF, etaW4_3MF, etaW4_4MF] := by rfl

private lemma cor14W2Level_pos (i : Fin 12) : 0 < cor14Weight2Level i := by fin_cases i <;> decide
private def cor14Weight2Exp : Fin 12 → (ℕ → ℤ) :=
  ![etaExp4 8 (-4) 0, etaExp4 0 (-4) 8, etaExp4 (-8) 20 (-8), etaExp8 4 (-6) 10 (-4),
    etaExp8 (-4) 10 (-6) 4, etaExp8 (-4) 6 6 (-4), etaExp8 4 (-2) (-2) 4, etaExpNine,
    etaExp16 2 (-5) 8 1 (-2), etaExp16 (-2) 1 8 (-5) 2, etaExp16 (-2) 1 6 1 (-2),
    etaExp16 2 (-5) 10 (-5) 2]
private def cor14Weight4Exp : Fin 4 → (ℕ → ℤ) :=
  ![etaExp2 (-8) 16, etaExp4 (-16) 40 (-16), etaExp4 8 (-8) 8, etaExp2 16 (-8)]
private lemma cor14Weight2_exists_MF : ∀ i : Fin 12,
    ∃ h : ModularForm ((Gamma0 (cor14Weight2Level i)).map (mapGL ℝ)) 2,
      h ∈ eisensteinSpace 2 (cor14Weight2Level i) ∧ (∀ z : ℍ, h z = cor14Weight2List i z) ∧
      (∀ z : ℍ, h z = etaQuotient (cor14Weight2Level i) (cor14Weight2Exp i) z)
  | 0 => ⟨etaW2_1MF, etaW2_1MF_mem_eisensteinSpace, fun _ ↦ rfl, etaW2_1MF_eq_etaQuotient⟩
  | 1 => ⟨etaW2_2MF, etaW2_2MF_mem_eisensteinSpace, fun _ ↦ rfl, etaW2_2MF_eq_etaQuotient⟩
  | 2 => ⟨etaW2_3MF, etaW2_3MF_mem_eisensteinSpace, fun _ ↦ rfl, etaW2_3MF_eq_etaQuotient⟩
  | 3 => ⟨etaW2_4MF, etaW2_4MF_mem_eisensteinSpace, fun _ ↦ rfl, etaW2_4MF_eq_etaQuotient⟩
  | 4 => ⟨etaW2_5MF, etaW2_5MF_mem_eisensteinSpace, fun _ ↦ rfl, etaW2_5MF_eq_etaQuotient⟩
  | 5 => ⟨etaW2_6MF, etaW2_6MF_mem_eisensteinSpace, fun _ ↦ rfl, etaW2_6MF_eq_etaQuotient⟩
  | 6 => ⟨etaW2_7MF, etaW2_7MF_mem_eisensteinSpace, fun _ ↦ rfl, etaW2_7MF_eq_etaQuotient⟩
  | 7 => ⟨etaNineMF, etaNineMF_mem_eisensteinSpace, fun _ ↦ rfl, etaNineMF_apply_eq_etaQuotient⟩
  | 8 => ⟨etaW2_9MF, etaW2_9MF_mem_eisensteinSpace, fun _ ↦ rfl, etaW2_9MF_eq_etaQuotient⟩
  | 9 => ⟨etaW2_10MF, etaW2_10MF_mem_eisensteinSpace, fun _ ↦ rfl, etaW2_10MF_eq_etaQuotient⟩
  | 10 => ⟨etaW2_11MF, etaW2_11MF_mem_eisensteinSpace, fun _ ↦ rfl, etaW2_11MF_eq_etaQuotient⟩
  | 11 => ⟨etaW2_12MF, etaW2_12MF_mem_eisensteinSpace, fun _ ↦ rfl, etaW2_12MF_eq_etaQuotient⟩
private lemma cor14Weight4_exists_MF : ∀ i : Fin 4,
    ∃ h : ModularForm ((Gamma0 (cor14Weight4Level i)).map (mapGL ℝ)) 4,
      h ∈ eisensteinSpace 4 (cor14Weight4Level i) ∧ (∀ z : ℍ, h z = cor14Weight4List i z) ∧
      (∀ z : ℍ, h z = etaQuotient (cor14Weight4Level i) (cor14Weight4Exp i) z)
  | 0 => ⟨etaW4_1MF, etaW4_1MF_mem_eisensteinSpace, fun _ ↦ rfl, etaW4_1MF_eq_etaQuotient⟩
  | 1 => ⟨etaW4_2MF, etaW4_2MF_mem_eisensteinSpace, fun _ ↦ rfl, etaW4_2MF_eq_etaQuotient⟩
  | 2 => ⟨etaW4_3MF, etaW4_3MF_mem_eisensteinSpace, fun _ ↦ rfl, etaW4_3MF_eq_etaQuotient⟩
  | 3 => ⟨etaW4_4MF, etaW4_4MF_mem_eisensteinSpace, fun _ ↦ rfl, etaW4_4MF_eq_etaQuotient⟩
private lemma descent_to_primitive_etaQuotient {p : ℕ} (hp : p.Prime) (m : ℕ) {k : ℕ}
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k} (hf : f ∈ eisensteinSpace k (p ^ m))
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r : ℕ → ℤ} (hfeq : ∀ z : ℍ, f z = c₀ * etaQuotient (p ^ m) r z) :
    ∃ (m' : ℕ), m' ≤ m ∧ ∃ (g : ModularForm ((Gamma0 (p ^ m')).map (mapGL ℝ)) k),
      g ∈ primitiveSpace k (p ^ m') ∧ ∃ (t : ℕ) (ht : 0 < t), t * p ^ m' ∣ p ^ m ∧
        (∀ z : ℍ, f z = g (scaleUHP t ht z)) ∧
        ∃ r' : ℕ → ℤ, ∀ z : ℍ, g z = c₀ * etaQuotient (p ^ m') r' z := by
  obtain ⟨m', hm', g, hg, _, t, ht, htdvd, hfg⟩ := exists_primitive_of_mem_eisensteinSpace_prime_pow
    hp m hf fun h0 ↦ mul_ne_zero hc₀ (etaQuotient_ne_zero _ _ UpperHalfPlane.I)
      (by rw [← hfeq, h0]; rfl)
  obtain ⟨s, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp htdvd
  have hsc := (etaQuotient_scale_descent_prime_pow hp (by omega : s ≤ m) hc₀ (fun z ↦ by
    have h := SlashInvariantFormClass.periodic_comp_ofComplex g
      (one_mem_strictPeriods_Gamma0_map (p ^ m')) (z : ℂ)
    simp only [Function.comp_apply, ofReal_one, ofComplex_apply_of_im_pos z.im_pos] at h
    rwa [show ofComplex ((z : ℂ) + 1) = (1 : ℝ) +ᵥ z from UpperHalfPlane.ext (by
      rw [ofComplex_apply_of_im_pos (by simpa using z.im_pos), coe_vadd]; push_cast; ring)] at h)
    (fun z ↦ by rw [← hfg z, hfeq z])).2
  exact ⟨m', hm', g, hg, p ^ s, ht, by rw [← pow_add]; exact pow_dvd_pow p (by omega), hfg,
    fun u ↦ r (p ^ s * u), (etaQuotient_level_descent_prime_pow hp (by omega) g hc₀ hsc).2⟩
private lemma match_cor14_finish {k M N : ℕ} (hk : Even k) (hk2 : 2 ≤ k) (hlev : M = N)
    {g : ModularForm ((Gamma0 N).map (mapGL ℝ)) k} {hMF : ModularForm ((Gamma0 M).map (mapGL ℝ)) k}
    {hlist : ℍ → ℂ} {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {r s : ℕ → ℤ} (hg : g ∈ primitiveSpace k N)
    (hgeq : ∀ z : ℍ, g z = c₀ * etaQuotient N r z) (hh_eis : hMF ∈ eisensteinSpace k M)
    (hh_list : ∀ z : ℍ, hMF z = hlist z) (hh_eta : ∀ z : ℍ, hMF z = etaQuotient M s z)
    (hdeq : ∀ d ∈ N.divisors, r d = s d) : ∃ c : ℚ, c ≠ 0 ∧ ∀ z : ℍ, g z = (c : ℂ) * hlist z := by
  subst hlev; have hgi (z : ℍ) : g z = c₀ * hMF z := by
    rw [hgeq z, hh_eta z]; exact congrArg (c₀ * ·) (etaQuotient_div_congr_eq rfl hdeq z)
  obtain ⟨α, _, hα⟩ := mem_eisensteinSpace_iff.mp (mem_primitiveSpace_iff.mp hg).1
  obtain ⟨β, _, hβ⟩ := mem_eisensteinSpace_iff.mp hh_eis
  have ⟨d, hd, hβd⟩ : ∃ d ∈ M.divisors, β d ≠ 0 := by
    by_contra hall; push Not at hall; exact etaQuotient_ne_zero _ _ UpperHalfPlane.I
      (by rw [← hh_eta, hβ]; exact sum_eq_zero fun d _ ↦ by simp [hall d.1 d.2])
  have hc₀_eq : c₀ = ((α d / β d : ℚ) : ℂ) := by
    push_cast; exact eq_div_of_mul_eq (by exact_mod_cast hβd) (sub_eq_zero.mp
      (eisensteinSeries_linIndep hk hk2 (fun u ↦ (α u : ℂ) - c₀ * (β u : ℂ)) (fun z ↦ by
        have h0 := hgi z; rw [hα z, hβ z, mul_sum, ← sub_eq_zero, ← sum_sub_distrib] at h0
        exact h0 ▸ sum_congr rfl fun _ _ ↦ by ring) hd)).symm
  exact ⟨α d / β d, by exact_mod_cast hc₀_eq ▸ hc₀, fun z ↦ by rw [hgi z, hh_list z, hc₀_eq]⟩
private lemma cor14_backward_aux {k M N t : ℕ} (hM : 0 < M) (hN : 0 < N) (ht : 0 < t)
    (hdvd : t * M ∣ N) (c : ℚ) {h : ModularForm ((Gamma0 M).map (mapGL ℝ)) k}
    {hlist : ℍ → ℂ} {s : ℕ → ℤ} (hh_eis : h ∈ eisensteinSpace k M)
    (hh_list : ∀ z : ℍ, h z = hlist z) (hh_eta : ∀ z : ℍ, h z = etaQuotient M s z) :
    ∃ (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) k) (r : ℕ → ℤ), f ∈ eisensteinSpace k N ∧
      (∀ z : ℍ, f z = (c : ℂ) * hlist (scaleUHP t ht z)) ∧
      (∀ z : ℍ, f z = (c : ℂ) * etaQuotient N r z) := by
  have : NeZero t := ⟨ht.ne'⟩; obtain ⟨α, hα2, hαeq⟩ := mem_eisensteinSpace_iff.mp hh_eis
  have hsub := image_mul_divisors_sub hN hdvd
  have hinj : ∀ a ∈ M.divisors, ∀ b ∈ M.divisors, t * a = t * b → a = b :=
    fun _ _ _ _ ↦ Nat.eq_of_mul_eq_mul_left ht
  refine ⟨(c : ℂ) • levelRaise t (Gamma0_map_le_conjAct_scaleGL_of_dvd hdvd) h, scaleExp t M s,
    rat_smul_mem_eisensteinSpace c (mem_eisensteinSpace_iff.mpr ⟨scaleExp t M α, fun hk2 ↦ by
      rw [← sum_subset hsub fun _ _ hn ↦ by simp [scaleExp_not_mem ht hM hn], sum_image hinj,
        show ∑ d ∈ M.divisors, scaleExp t M α (t * d) / ((t * d : ℕ) : ℚ) =
          (t : ℚ)⁻¹ * ∑ d ∈ M.divisors, α d / (d : ℚ) by
          rw [mul_sum]; refine sum_congr rfl fun d hd ↦ ?_; rw [scaleExp_mul ht hd, Nat.cast_mul]
          ring,
        hα2 hk2, mul_zero],
      fun z ↦ by
        rw [levelRaise_apply, ← scaleUHP_def t ht, hαeq,
          sum_attach_eis (fun u ↦ ((scaleExp t M α u : ℚ) : ℂ)),
          ← sum_subset hsub fun _ _ hn ↦ by simp [scaleExp_not_mem ht hM hn], sum_image hinj,
          ← sum_attach M.divisors]
        exact sum_congr rfl fun d _ ↦ by
          simp only [Nat.mul_pos ht (pos_of_mem_divisors d.2), ↓reduceDIte, scaleExp_mul ht d.2]
          congr 2; exact UpperHalfPlane.ext (by simp [coe_scaleUHP]; ring)⟩),
    fun _ ↦ by simp only [smul_apply, smul_eq_mul, levelRaise_apply, ← scaleUHP_def t ht, hh_list],
    fun _ ↦ by simp only [smul_apply, smul_eq_mul, levelRaise_apply, ← scaleUHP_def t ht, hh_eta,
      etaQuotient_scale_dvd ht hM hN hdvd]⟩
private lemma eq_eta4 {r : ℕ → ℤ} {a b c : ℤ} (h : (r 1, r 2, r 4) = (a, b, c)) :
    ∀ d ∈ (4 : ℕ).divisors, r d = etaExp4 a b c d := by
  rintro d hd; fin_cases hd <;> simp_all [etaExp4_def]
private lemma eq_eta8 {r : ℕ → ℤ} {a b c d : ℤ} (h : (r 1, r 2, r 4, r 8) = (a, b, c, d)) :
    ∀ u ∈ (8 : ℕ).divisors, r u = etaExp8 a b c d u := by
  rintro u hu; fin_cases hu <;> simp_all [etaExp8_def]
private lemma eq_eta16 {r : ℕ → ℤ} {a b c d e : ℤ}
    (h : (r 1, r 2, r 4, r 8, r 16) = (a, b, c, d, e)) :
    ∀ u ∈ (16 : ℕ).divisors, r u = etaExp16 a b c d e u := by
  rintro u hu; fin_cases hu <;> simp_all [etaExp16_def]

/-- **Corollary 1.4(1), forward**: eta quotients in `ℰ_2(p^m)`. -/
theorem corollary_1_4_part1_forward {p : ℕ} (hp : p.Prime) (m : ℕ)
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) 2} (hf : f ∈ eisensteinSpace 2 (p ^ m))
    (heta : ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∃ r : ℕ → ℤ, ∀ z : ℍ, f z = c₀ * etaQuotient (p ^ m) r z) :
    ∃ (i : Fin 12) (c : ℚ) (t : ℕ) (ht : 0 < t), c ≠ 0 ∧ t * cor14Weight2Level i ∣ p ^ m ∧
      ∀ z : ℍ, f z = (c : ℂ) * cor14Weight2List i (scaleUHP t ht z) := by
  obtain ⟨c₀, hc₀, r, hfeq⟩ := heta
  obtain ⟨m', _, g, hg, t, ht, htdvd, hfg, r', hgeq⟩ :=
    descent_to_primitive_etaQuotient hp m hf hc₀ hfeq
  have hpm' : p ^ m' = 4 ∨ p ^ m' = 8 ∨ p ^ m' = 9 ∨ p ^ m' = 16 := by
    rcases theorem_1_3 hp m' even_two le_rfl hg ⟨c₀, hc₀, r', hgeq⟩ with h | h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;> omega
  have ⟨i, hlev, hdeq⟩ : ∃ i : Fin 12,
      cor14Weight2Level i = p ^ m' ∧ ∀ d ∈ (p ^ m').divisors, r' d = cor14Weight2Exp i d := by
    generalize p ^ m' = N at g hg hgeq hpm'; rcases hpm' with rfl | rfl | rfl | rfl
    · rcases primitive_etaQuotient_2_4_exps hc₀ hgeq with h | h | h <;>
        [exact ⟨0, rfl, eq_eta4 h⟩; exact ⟨1, rfl, eq_eta4 h⟩; exact ⟨2, rfl, eq_eta4 h⟩]
    · rcases primitive_etaQuotient_2_8_exps hg hc₀ hgeq with h | h | h | h <;>
        [exact ⟨3, rfl, eq_eta8 h⟩; exact ⟨4, rfl, eq_eta8 h⟩; exact ⟨5, rfl, eq_eta8 h⟩;
          exact ⟨6, rfl, eq_eta8 h⟩]
    · have h := primitive_etaQuotient_2_9_exps hg hc₀ hgeq
      exact ⟨7, rfl, fun d hd ↦ by fin_cases hd <;> simp_all [cor14Weight2Exp, etaExpNine_apply]⟩
    · rcases primitive_etaQuotient_2_16_exps hg hc₀ hgeq with h | h | h | h <;>
        [exact ⟨8, rfl, eq_eta16 h⟩; exact ⟨9, rfl, eq_eta16 h⟩; exact ⟨10, rfl, eq_eta16 h⟩;
          exact ⟨11, rfl, eq_eta16 h⟩]
  obtain ⟨_, hh_eis, hh_list, hh_eta⟩ := cor14Weight2_exists_MF i
  obtain ⟨c, hc, hgi⟩ :=
    match_cor14_finish even_two le_rfl hlev hc₀ hg hgeq hh_eis hh_list hh_eta hdeq
  exact ⟨i, c, t, ht, hc, hlev ▸ htdvd, fun z ↦ by rw [hfg z, hgi]⟩
/-- Immediate trivial-extension form of Corollary 1.4(1). -/
theorem corollary_1_4_part1_trivialExt {p : ℕ} (hp : p.Prime) (m : ℕ)
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) 2} (hf : f ∈ eisensteinSpace 2 (p ^ m))
    (heta : ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∃ r : ℕ → ℤ, ∀ z : ℍ, f z = c₀ * etaQuotient (p ^ m) r z) :
    ∃ i : Fin 12, IsTrivialEisensteinExt (cor14Weight2List i) f :=
  let ⟨i, c, t, ht, hc, _, hfeq⟩ := corollary_1_4_part1_forward hp m hf heta
  ⟨i, (isTrivialEisensteinExt_iff _ _).mpr ⟨c, t, ht, hc, hfeq⟩⟩
/-- **Corollary 1.4(1), backward**: `c · h_i(t z) ∈ ℰ_2(N)`. -/
theorem corollary_1_4_part1_backward (i : Fin 12) (c : ℚ) {N t : ℕ}
    (hN : 0 < N) (ht : 0 < t) (hdvd : t * cor14Weight2Level i ∣ N) :
    ∃ (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) 2) (r : ℕ → ℤ), f ∈ eisensteinSpace 2 N ∧
      (∀ z : ℍ, f z = (c : ℂ) * cor14Weight2List i (scaleUHP t ht z)) ∧
      (∀ z : ℍ, f z = (c : ℂ) * etaQuotient N r z) :=
  let ⟨_, hh_eis, hh_list, hh_eta⟩ := cor14Weight2_exists_MF i
  cor14_backward_aux (cor14W2Level_pos i) hN ht hdvd c hh_eis hh_list hh_eta
/-- **Corollary 1.4(2), forward**: eta quotients in `ℰ_4(p^m)`. -/
theorem corollary_1_4_part2_forward {p : ℕ} (hp : p.Prime) (m : ℕ)
    {f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) 4} (hf : f ∈ eisensteinSpace 4 (p ^ m))
    (heta : ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∃ r : ℕ → ℤ, ∀ z : ℍ, f z = c₀ * etaQuotient (p ^ m) r z) :
    ∃ (i : Fin 4) (c : ℚ) (t : ℕ) (ht : 0 < t), c ≠ 0 ∧ t * cor14Weight4Level i ∣ p ^ m ∧
      ∀ z : ℍ, f z = (c : ℂ) * cor14Weight4List i (scaleUHP t ht z) := by
  obtain ⟨c₀, hc₀, r, hfeq⟩ := heta
  obtain ⟨m', _, g, hg, t, ht, htdvd, hfg, r', hgeq⟩ :=
    descent_to_primitive_etaQuotient hp m hf hc₀ hfeq
  have hpm' : p ^ m' = 2 ∨ p ^ m' = 4 := by
    rcases theorem_1_3 hp m' (by decide) (by omega) hg ⟨c₀, hc₀, r', hgeq⟩ with
      h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> omega
  have ⟨i, hlev, hdeq⟩ : ∃ i : Fin 4,
      cor14Weight4Level i = p ^ m' ∧ ∀ d ∈ (p ^ m').divisors, r' d = cor14Weight4Exp i d := by
    generalize p ^ m' = N at g hg hgeq hpm'; rcases hpm' with rfl | rfl
    · rcases primitive_etaQuotient_4_2_exps hc₀ hgeq with h | h <;>
        [exact ⟨0, rfl, fun d hd ↦ by fin_cases hd <;> simp_all [cor14Weight4Exp, etaExp2_def]⟩;
          exact ⟨3, rfl, fun d hd ↦ by fin_cases hd <;> simp_all [cor14Weight4Exp, etaExp2_def]⟩]
    · rcases primitive_etaQuotient_4_4_exps hg hc₀ hgeq with h | h <;>
        [exact ⟨1, rfl, eq_eta4 h⟩; exact ⟨2, rfl, eq_eta4 h⟩]
  obtain ⟨_, hh_eis, hh_list, hh_eta⟩ := cor14Weight4_exists_MF i
  obtain ⟨c, hc, hgi⟩ :=
    match_cor14_finish (by decide) (by omega) hlev hc₀ hg hgeq hh_eis hh_list hh_eta hdeq
  exact ⟨i, c, t, ht, hc, hlev ▸ htdvd, fun z ↦ by rw [hfg z, hgi]⟩
/-- **Corollary 1.4(2), backward**: `c · h_i(t z) ∈ ℰ_4(N)`. -/
theorem corollary_1_4_part2_backward (i : Fin 4) (c : ℚ) {N t : ℕ}
    (hN : 0 < N) (ht : 0 < t) (hdvd : t * cor14Weight4Level i ∣ N) :
    ∃ (f : ModularForm ((Gamma0 N).map (mapGL ℝ)) 4) (r : ℕ → ℤ), f ∈ eisensteinSpace 4 N ∧
      (∀ z : ℍ, f z = (c : ℂ) * cor14Weight4List i (scaleUHP t ht z)) ∧
      (∀ z : ℍ, f z = (c : ℂ) * etaQuotient N r z) :=
  let ⟨_, hh_eis, hh_list, hh_eta⟩ := cor14Weight4_exists_MF i
  cor14_backward_aux (by fin_cases i <;> decide) hN ht hdvd c hh_eis hh_list hh_eta
/-- **Corollary 1.4(3)**: no nonzero eta quotient in `ℰ_k(p^m)` (`k > 4`). -/
theorem corollary_1_4_part3 {p : ℕ} (hp : p.Prime) (m : ℕ) {k : ℕ} (hk : Even k) (hk4 : 4 < k)
    (f : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) k) :
    ¬ (f ∈ eisensteinSpace k (p ^ m) ∧
      ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∃ r : ℕ → ℤ, ∀ z : ℍ, f z = c₀ * etaQuotient (p ^ m) r z) := by
  rintro ⟨hf, c₀, hc₀, r, hfeq⟩
  obtain ⟨m', _, g, hg, _, _, _, _, r', hgeq⟩ := descent_to_primitive_etaQuotient hp m hf hc₀ hfeq
  rcases theorem_1_3 hp m' hk (by omega) hg ⟨c₀, hc₀, r', hgeq⟩ with h | h | h | h | h | h <;>
    simp only [Prod.mk.injEq] at h <;> omega

/-! ### 3. Weight-0 lemma, Corollary 1.5, and errata counterexamples -/

/-- Weight-`0` step ([AT19, Lemma 2.1]): `D(η_a) = c₀ η_b` implies weights `0` and `2`. -/
theorem etaWeight_eq_zero_of_ramanujanDeriv_eq_etaQuotient {N : ℕ} (hN : 0 < N)
    {a b : ℕ → ℤ} {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (heq : ∀ z : ℍ, ramanujanDeriv (etaQuotient N a) z = c₀ * etaQuotient N b z) :
    etaWeight N a = 0 ∧ etaWeight N b = 2 := by
  let f := etaQuotient N a; let g (z : ℍ) := ramanujanDeriv f z / f z
  let I₀ : ℍ := UpperHalfPlane.I; let M : SL(2, ℤ) := sl2zUnitCusp (N : ℤ)
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hg_eta (z : ℍ) : g z = c₀ * etaQuotient N (fun t ↦ b t - a t) z := by
    dsimp only [g, f]; rw [heq z, etaQuotient_div_sub_eq]
  let w₁ := ∑ t ∈ N.divisors, a t; let w₂ := ∑ t ∈ N.divisors, b t
  let wg := ∑ t ∈ N.divisors, (b t - a t); have hwg_eq : wg = w₂ - w₁ := sum_sub_distrib _ _
  have hM : M ∈ Gamma0 N := by rw [mem_Gamma0_iff_dvd, sl2zUnitCusp_10]
  obtain ⟨ψ, hψ12, hψ⟩ := exists_etaQuotient_sq_transform_rootOfUnity a hM
  obtain ⟨χ, hχ12, hχ⟩ := exists_etaQuotient_sq_transform_rootOfUnity (fun t ↦ b t - a t) hM
  let z (n : ℕ) : ℍ := (n : ℝ) +ᵥ I₀; let x (n : ℕ) : ℂ := denom M (z n)
  let b₁ : ℂ := ((w₁ : ℂ) / (4 * Real.pi * Complex.I)) * (N : ℂ)
  have hx_inj : Function.Injective x := fun n₁ n₂ h ↦ by
    have hv (n : ℕ) : x n = (N : ℂ) * ((n : ℂ) + Complex.I) + 1 := by
      change (((M 1 0 : ℤ) : ℝ) : ℂ) * ((z n : ℍ) : ℂ) + (((M 1 1 : ℤ) : ℝ) : ℂ) = _
      rw [sl2zUnitCusp_10, sl2zUnitCusp_11]; simp [z, I₀, coe_vadd]
    rw [hv, hv] at h; exact Nat.cast_injective (mul_left_cancel₀ hN0 (by linear_combination h))
  have hg_per (n : ℕ) : g (z n) = g I₀ := by
    simp only [g, f, ramanujanDeriv_etaQuotient_div]; congr 1; refine sum_congr rfl fun d _ ↦ ?_
    have hd := pos_of_mem_divisors d.2; congr 1
    have hp := (eisensteinSeries_periodic even_two le_rfl).nat_mul (d.1 * n) (scaleUHP d.1 hd I₀)
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos (scaleUHP d.1 hd I₀).im_pos] at hp
    rw [← hp]; congr 1; exact UpperHalfPlane.ext (by
      rw [ofComplex_apply_of_im_pos (by simp [coe_scaleUHP, add_im, hd, I₀.im_pos])]
      simp only [coe_scaleUHP, coe_vadd, z]; push_cast; ring)
  have hrel (n : ℕ) : χ * g I₀ ^ 2 * x n ^ wg = (g I₀ * x n ^ (2 : ℕ) + b₁ * x n) ^ 2 := by
    have hmd := etaQuotient_mdifferentiable N a; have hne := etaQuotient_ne_zero N a
    have hlog2 := ramanujanDeriv_logDeriv_SL_smul (by simpa only [sq, Pi.mul_def] using hmd.mul hmd)
      (fun v ↦ pow_ne_zero 2 (hne v)) M w₁
      (fun h0 ↦ zero_ne_one (by rw [← hψ12, h0]; norm_num)) hψ (z n)
    have hDsq (v : ℍ) : ramanujanDeriv (fun u ↦ f u ^ 2) v / f v ^ 2 = 2 * g v := by
      have hm := ramanujanDeriv_mul hmd hmd v; simp only [← sq] at hm
      dsimp only [g, f]; rw [hm]; field_simp [hne v]; ring
    rw [hDsq (M • z n), hDsq (z n), hg_per n] at hlog2; have hx0 : x n ≠ 0 := denom_ne_zero M (z n)
    have hgM : g (M • z n) = g I₀ * x n ^ (2 : ℕ) + b₁ * x n := by
      change x n ^ (-2 : ℤ) * (2 * g (M • z n)) =
        2 * g I₀ + (w₁ : ℂ) / (2 * Real.pi * Complex.I) * (((M 1 0 : ℤ) : ℂ) / x n) at hlog2
      rw [sl2zUnitCusp_10, show x n ^ (-2 : ℤ) = (x n ^ (2 : ℕ))⁻¹ by simp] at hlog2
      dsimp only [b₁]; field_simp [hpi, I_ne_zero, hx0] at hlog2 ⊢; linear_combination hlog2
    have hgsq : g (M • z n) ^ 2 = χ * x n ^ wg * g I₀ ^ 2 := by
      rw [← hg_per n, hg_eta (M • z n), hg_eta (z n), mul_pow, mul_pow, hχ (z n)]; ring
    rw [hgM] at hgsq; linear_combination -hgsq
  have hgz0 : g I₀ ≠ 0 := by rw [hg_eta]; exact mul_ne_zero hc₀ (etaQuotient_ne_zero _ _ _)
  have hpoly0 (P : Polynomial ℂ) (hev : ∀ n : ℕ, P.eval (x n) = 0) : P = 0 := by
    by_contra hP; exact (Set.infinite_univ.image hx_inj.injOn).not_finite
      (P.roots.toFinset.finite_toSet.subset fun _ ⟨n, _, hn⟩ ↦ by
        rw [mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, ← hn]; exact hev n)
  let X : Polynomial ℂ := Polynomial.X; let C : ℂ → Polynomial ℂ := Polynomial.C
  let Q := C (g I₀ ^ 2) * X ^ 4 + C (2 * g I₀ * b₁) * X ^ 3 + C (b₁ ^ 2) * X ^ 2
  have hwg0 : 0 ≤ wg := by
    by_contra hlt; obtain ⟨k, hkp, hk⟩ : ∃ k : ℕ, 0 < k ∧ wg = -(k : ℤ) :=
      ⟨(-wg).toNat, by omega, by omega⟩
    have hc0 := congrArg (fun P : Polynomial ℂ ↦ P.eval 0) (hpoly0 (X ^ k * Q - C (χ * g I₀ ^ 2))
      fun n ↦ by have hx0 : x n ≠ 0 := denom_ne_zero M (z n); have hr := hrel n
                 rw [hk, _root_.zpow_neg, zpow_natCast] at hr; field_simp [hx0] at hr
                 simp [Q, C, X]; linear_combination -hr)
    simp [C, X, hkp.ne'] at hc0
    exact hc0.elim (fun h0 ↦ zero_ne_one (by rw [← hχ12, h0]; norm_num)) hgz0
  obtain ⟨k, hk⟩ : ∃ k : ℕ, wg = k := ⟨wg.toNat, (Int.toNat_of_nonneg hwg0).symm⟩
  have hcf (m : ℕ) := congrArg (fun P : Polynomial ℂ ↦ P.coeff m)
    (hpoly0 (C (χ * g I₀ ^ 2) * X ^ k - Q) fun n ↦ by
      have hr := hrel n; rw [hk, zpow_natCast] at hr; simp [Q, C, X]; linear_combination hr)
  simp only [Q, C, X, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hcf
  have hk4 : k = 4 := by by_contra hne; exact hgz0 (by simpa [Ne.symm hne] using hcf 4)
  have hw₁0 : w₁ = 0 := by
    have hc2 := hcf 2; subst hk4
    exact_mod_cast (by simpa [b₁, hN0, hpi, I_ne_zero] using hc2 : (w₁ : ℂ) = 0)
  exact ⟨by rw [etaWeight_def]; simp [← Int.cast_sum, show ∑ t ∈ N.divisors, a t = 0 from hw₁0],
    by rw [etaWeight_def, show ∑ t ∈ N.divisors, (b t : ℚ) = 4 by
      rw [← Int.cast_sum]; exact_mod_cast (by omega : w₂ = 4)]; norm_num⟩

/-- Primitive (`gcd = 1`) antiderivative exponent tuples for Corollary 1.5. -/
def cor15PrimExp : Fin 12 → (ℕ → ℤ) :=
  ![etaExp4 1 (-3) 2, etaExp4 (-2) 3 (-1), etaExp4 (-1) 0 1, etaExp8 2 (-5) 1 2,
    etaExp8 (-2) (-1) 5 (-2), etaExp8 (-2) 1 (-1) 2, etaExp8 (-2) 7 (-7) 2,
    fun t ↦ if t = 1 then -1 else if t = 9 then 1 else 0, etaExp16 2 (-5) 2 (-1) 2,
    etaExp16 (-2) 1 (-2) 5 (-2), etaExp16 (-2) 1 0 (-1) 2, etaExp16 (-2) 5 0 (-5) 2]
theorem cor15PrimExp_def : cor15PrimExp =
    ![etaExp4 1 (-3) 2, etaExp4 (-2) 3 (-1), etaExp4 (-1) 0 1, etaExp8 2 (-5) 1 2,
      etaExp8 (-2) (-1) 5 (-2), etaExp8 (-2) 1 (-1) 2, etaExp8 (-2) 7 (-7) 2,
      fun t ↦ if t = 1 then -1 else if t = 9 then 1 else 0, etaExp16 2 (-5) 2 (-1) 2,
      etaExp16 (-2) 1 (-2) 5 (-2), etaExp16 (-2) 1 0 (-1) 2, etaExp16 (-2) 5 0 (-5) 2] := by rfl
/-- The 12 primitive (`gcd = 1`) antiderivative eta quotients for Corollary 1.5. -/
noncomputable def cor15PrimList (i : Fin 12) : ℍ → ℂ :=
  etaQuotient (cor14Weight2Level i) (cor15PrimExp i)
theorem cor15PrimList_def (i : Fin 12) :
    cor15PrimList i = etaQuotient (cor14Weight2Level i) (cor15PrimExp i) := by rfl
/-- The 12 printed antiderivative exponent tuples in Corollary 1.5 (`main.tex` lines 386–399). -/
def cor15PaperExp (i : Fin 12) (t : ℕ) : ℤ :=
  (![8, 1, 8, 2, 1, 2, 1, 3, 1, 1, 1, 1] : Fin 12 → ℤ) i * cor15PrimExp i t
theorem cor15PaperExp_def (i : Fin 12) : cor15PaperExp i = fun t ↦
    (![8, 1, 8, 2, 1, 2, 1, 3, 1, 1, 1, 1] : Fin 12 → ℤ) i * cor15PrimExp i t := by rfl
/-- The 12 printed antiderivative eta quotients in Corollary 1.5 (`main.tex` lines 386–399). -/
noncomputable def cor15PaperList (i : Fin 12) : ℍ → ℂ :=
  etaQuotient (cor14Weight2Level i) (cor15PaperExp i)
theorem cor15PaperList_def (i : Fin 12) :
    cor15PaperList i = etaQuotient (cor14Weight2Level i) (cor15PaperExp i) := by rfl
private def cor15PrimScale : Fin 12 → ℚ := ![1/8, 2, 1/8, 1/2, 2, 1/2, 2, 1/3, 1, 2, 1, 2]
private lemma cor15PrimList_logDeriv (i : Fin 12) (z : ℍ) :
    ramanujanDeriv (cor15PrimList i) z / cor15PrimList i z =
      (cor15PrimScale i : ℂ) * cor14Weight2List i z := by
  rw [cor15PrimList_def, ramanujanDeriv_etaQuotient_div,
    sum_attach_eis (fun t ↦ (t : ℂ) * (cor15PrimExp i t : ℂ)) z]
  fin_cases i <;> simp [cor14Weight2Level, cor15PrimExp, cor15PrimScale, cor14Weight2List,
    show (4 : ℕ).divisors = {1, 2, 4} by decide, show (8 : ℕ).divisors = {1, 2, 4, 8} by decide,
    show (9 : ℕ).divisors = {1, 3, 9} by decide,
    show (16 : ℕ).divisors = {1, 2, 4, 8, 16} by decide, etaExp4_def, etaExp8_def, etaExp16_def,
    etaW2_1MF_apply, etaW2_2MF_apply, etaW2_3MF_apply, etaW2_4MF_apply, etaW2_5MF_apply,
    etaW2_6MF_apply, etaW2_7MF_apply, etaNineMF_apply, etaW2_9MF_apply, etaW2_10MF_apply,
    etaW2_11MF_apply, etaW2_12MF_apply] <;> ring

/-- **Corollary 1.5 (repaired, unrestricted)**: `D(η_a) = c₀ η_b` iff
`η_a(z) = cor15PrimList i (t z)^ℓ` (`t · N_i ∣ p^m`, `ℓ ≠ 0`). -/
theorem corollary_1_5_repaired {p : ℕ} (hp : p.Prime) (m : ℕ) (a : ℕ → ℤ) :
    (∃ (b : ℕ → ℤ) (c₀ : ℂ), c₀ ≠ 0 ∧
        ∀ z : ℍ, ramanujanDeriv (etaQuotient (p ^ m) a) z = c₀ * etaQuotient (p ^ m) b z) ↔
      ∃ (i : Fin 12) (t : ℕ) (ht : 0 < t) (ℓ : ℤ), t * cor14Weight2Level i ∣ p ^ m ∧ ℓ ≠ 0 ∧
        ∀ z : ℍ, etaQuotient (p ^ m) a z = cor15PrimList i (scaleUHP t ht z) ^ ℓ := by
  have hpm : 0 < p ^ m := pow_pos hp.pos m
  have hmd (i : Fin 12) : MDiff (cor15PrimList i) :=
    cor15PrimList_def i ▸ etaQuotient_mdifferentiable _ _
  have hscQ (i : Fin 12) : cor15PrimScale i ≠ 0 := by fin_cases i <;> norm_num [cor15PrimScale]
  constructor
  · rintro ⟨b, c₀, hc₀, hDeq⟩
    have hsum_a : ∑ d ∈ (p ^ m).divisors, a d = 0 := by
      have hwt := (etaWeight_eq_zero_of_ramanujanDeriv_eq_etaQuotient hpm hc₀ hDeq).1
      rw [etaWeight_def] at hwt
      exact_mod_cast (by linarith : ∑ d ∈ (p ^ m).divisors, (a d : ℚ) = 0)
    let G : ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) 2 :=
      ∑ d ∈ ((p ^ m).divisors.erase 1).attach, (a d.1 : ℂ) • eisensteinDiffMF (p ^ m) d.1
        (by have hm := mem_erase.mp d.2; have := pos_of_mem_divisors hm.2; omega)
        (dvd_of_mem_divisors (mem_erase.mp d.2).2)
    have hG_mem : G ∈ eisensteinSpace 2 (p ^ m) := by
      have : NeZero (p ^ m) := ⟨hpm.ne'⟩; exact sum_induction _ (· ∈ eisensteinSpace 2 (p ^ m))
        (fun _ _ ↦ add_mem_eisensteinSpace) (zero_mem_eisensteinSpace 2 (p ^ m)) fun d _ ↦ by
          simpa using rat_smul_mem_eisensteinSpace (a d.1 : ℚ)
            (eisensteinDiffMF_mem_eisensteinSpace _ _)
    have hG_apply (z : ℍ) :
        G z = ramanujanDeriv (etaQuotient (p ^ m) a) z / etaQuotient (p ^ m) a z := by
      rw [ramanujanDeriv_etaQuotient_div, sum_attach_eis (fun t ↦ (t : ℂ) * (a t : ℂ)) z]
      have h1 : 1 ∈ (p ^ m).divisors := one_mem_divisors.mpr hpm.ne'
      have ha1 : (a 1 : ℂ) = -∑ d ∈ (p ^ m).divisors.erase 1, (a d : ℂ) := by
        have := add_sum_erase _ a h1
        exact_mod_cast (by linarith : a 1 = -∑ d ∈ (p ^ m).divisors.erase 1, a d)
      have hsm (s : Finset {x // x ∈ (p ^ m).divisors.erase 1})
          (F : _ → ModularForm ((Gamma0 (p ^ m)).map (mapGL ℝ)) 2) :
          (∑ d ∈ s, F d) z = ∑ d ∈ s, F d z :=
        s.induction_on (by simp) fun _ _ hi ih ↦ by rw [sum_insert hi, sum_insert hi, add_apply, ih]
      rw [← add_sum_erase _ _ h1, show G z = ∑ d ∈ (p ^ m).divisors.erase 1,
          ((a d : ℂ) * eisensteinSeries 2 z - ((d : ℂ) * (a d : ℂ)) *
            if hd : 0 < d then eisensteinSeries 2 (scaleUHP d hd z) else 0) by
        dsimp only [G]; rw [hsm, ← sum_attach ((p ^ m).divisors.erase 1)]
        exact sum_congr rfl fun d _ ↦ by simp only [smul_apply, smul_eq_mul,
          eisensteinDiffMF_apply, pos_of_mem_divisors (mem_erase.mp d.2).2, ↓reduceDIte]; ring]
      simp only [sum_sub_distrib, ← sum_mul, dite_eq_left_iff.mpr (fun h ↦ absurd Nat.one_pos h),
        Nat.cast_one, one_mul, scaleUHP_one, ha1]; ring
    obtain ⟨i, c, t, ht, hc, hdvd, hGc⟩ := corollary_1_4_part1_forward hp m hG_mem
      ⟨c₀, hc₀, fun d ↦ b d - a d, fun z ↦ by rw [hG_apply z, hDeq z, etaQuotient_div_sub_eq]⟩
    have hM := cor14W2Level_pos i; let q : ℚ := c / (cor15PrimScale i * (t : ℚ))
    let s := scaleExp t (cor14Weight2Level i) (cor15PrimExp i)
    have ha_eq (u : ℕ) (hu : u ∈ (p ^ m).divisors) : (a u : ℚ) = q * (s u : ℚ) := by
      exact_mod_cast etaQuotient_logDeriv_unique (a := a) (b := s) (q := (q : ℂ)) (fun z ↦ by
        rw [← hG_apply z, hGc z, ← show (fun w ↦ cor15PrimList i (scaleUHP t ht w)) =
            etaQuotient (p ^ m) s from funext fun w ↦ by
              rw [cor15PrimList_def, etaQuotient_scale_dvd ht hM hpm hdvd],
          ramanujanDeriv_scaleUHP (hmd i) t ht z, mul_div_assoc, cor15PrimList_logDeriv]
        dsimp only [q]; push_cast; field_simp [show (cor15PrimScale i : ℂ) ≠ 0 by
          exact_mod_cast hscQ i, show (t : ℂ) ≠ 0 by exact_mod_cast ht.ne']) hu
    let b12 : Fin 12 → ℕ × ℤ × ℕ × ℤ := ![(1, 1, 1, 0), (4, -1, 1, 0), (4, 1, 1, 0), (4, 1, 1, 0),
      (2, -1, 1, 0), (2, 1, 1, 0), (1, 3, 2, 1), (9, 1, 1, 0), (8, -1, 1, 0), (2, 1, 1, 0),
      (2, 1, 1, 0), (1, 2, 2, 1)]
    let ℓ : ℤ := (b12 i).2.1 * a (t * (b12 i).1) + (b12 i).2.2.2 * a (t * (b12 i).2.2.1)
    have hqℓ : q = (ℓ : ℚ) := by
      have hm (v : ℕ) (hv : v ∈ (cor14Weight2Level i).divisors) :
          (a (t * v) : ℚ) = q * (cor15PrimExp i v : ℚ) := by
        simpa only [s, scaleExp_mul ht hv] using ha_eq (t * v) (mem_divisors.mpr
          ⟨(Nat.mul_dvd_mul_left t (dvd_of_mem_divisors hv)).trans hdvd, hpm.ne'⟩)
      have hbez : ((b12 i).2.1 : ℚ) * (cor15PrimExp i (b12 i).1 : ℚ) +
          ((b12 i).2.2.2 : ℚ) * (cor15PrimExp i (b12 i).2.2.1 : ℚ) = 1 := by
        fin_cases i <;>
          simp [b12, cor15PrimExp, etaExp4_def, etaExp8_def, etaExp16_def] <;> norm_num
      dsimp only [ℓ]; push_cast
      rw [hm (b12 i).1 (by fin_cases i <;> decide), hm (b12 i).2.2.1 (by fin_cases i <;> decide)]
      linear_combination -q * hbez
    have hq0 : q ≠ 0 := div_ne_zero hc (mul_ne_zero (hscQ i) (by exact_mod_cast ht.ne'))
    refine ⟨i, t, ht, ℓ, hdvd, by exact_mod_cast (hqℓ ▸ hq0), fun z ↦ ?_⟩
    rw [cor15PrimList_def, etaQuotient_scale_dvd ht hM hpm hdvd, etaQuotient_zpow_eq]
    exact etaQuotient_div_congr_eq rfl (fun u hu ↦ by
      have h := ha_eq u hu; rw [hqℓ] at h; exact_mod_cast h) z
  · rintro ⟨i, t, ht, ℓ, hdvd, hℓ, haeq⟩
    obtain ⟨_, _, hh_list, hh_eta⟩ := cor14Weight2_exists_MF i
    let s := scaleExp t (cor14Weight2Level i) (cor15PrimExp i); have hM := cor14W2Level_pos i
    refine ⟨fun u ↦ scaleExp t (cor14Weight2Level i) (cor14Weight2Exp i) u + a u,
      (ℓ : ℂ) * (t : ℂ) * (cor15PrimScale i : ℂ), mul_ne_zero (mul_ne_zero (by exact_mod_cast hℓ)
        (by exact_mod_cast ht.ne')) (by exact_mod_cast hscQ i), fun z ↦ ?_⟩
    have hlog : ramanujanDeriv (etaQuotient (p ^ m) a) z / etaQuotient (p ^ m) a z =
        (ℓ : ℂ) * ((t : ℂ) * ((cor15PrimScale i : ℂ) * cor14Weight2List i (scaleUHP t ht z))) := by
      have hs : (fun w ↦ cor15PrimList i (scaleUHP t ht w)) = etaQuotient (p ^ m) s :=
        funext fun w ↦ by rw [cor15PrimList_def, etaQuotient_scale_dvd ht hM hpm hdvd]
      rw [show etaQuotient (p ^ m) a = etaQuotient (p ^ m) (fun u ↦ ℓ * s u) from funext fun w ↦ by
          rw [haeq w, congrFun hs w, etaQuotient_zpow_eq],
        ramanujanDeriv_etaQuotient_div, ← cor15PrimList_logDeriv, ← mul_div_assoc,
        ← ramanujanDeriv_scaleUHP (hmd i) t ht z, hs, congrFun hs z,
        ramanujanDeriv_etaQuotient_div, mul_neg, mul_sum]
      exact congrArg (- ·) (sum_congr rfl fun _ _ ↦ by push_cast; ring)
    rw [(div_eq_iff (etaQuotient_ne_zero (p ^ m) a z)).mp hlog, ← hh_list, hh_eta,
      etaQuotient_scale_dvd ht hM hpm hdvd, ← etaQuotient_mul_eq]; ring
/-- Immediate trivial-extension form of Corollary 1.5 (repaired). -/
theorem corollary_1_5_repaired_trivialExt {p : ℕ} (hp : p.Prime) (m : ℕ) (a : ℕ → ℤ)
    (h : ∃ (b : ℕ → ℤ) (c₀ : ℂ), c₀ ≠ 0 ∧
      ∀ z : ℍ, ramanujanDeriv (etaQuotient (p ^ m) a) z = c₀ * etaQuotient (p ^ m) b z) :
    ∃ i : Fin 12, IsTrivialDerivExt (cor15PrimList i) (etaQuotient (p ^ m) a) :=
  let ⟨i, t, ht, ℓ, _, hℓ, haeq⟩ := (corollary_1_5_repaired hp m a).mp h
  ⟨i, (isTrivialDerivExt_iff _ _).mpr ⟨t, ht, ℓ, hℓ, haeq⟩⟩
/-- **Corollary 1.5 (paper list, primitive integer-`q`-order case)**: if `a 1 ≠ 0` and
`24 ∣ etaQOrder24 (p^m) a`, then `D(η_a) = c₀ η_b` iff `η_a = cor15PaperList i ^ ℓ`. -/
theorem corollary_1_5_paper_list_of_primitive_intOrder {p : ℕ} (hp : p.Prime) (m : ℕ)
    {a : ℕ → ℤ} (ha1 : a 1 ≠ 0) (hint : (24 : ℤ) ∣ etaQOrder24 (p ^ m) a) :
    (∃ (b : ℕ → ℤ) (c₀ : ℂ), c₀ ≠ 0 ∧
        ∀ z : ℍ, ramanujanDeriv (etaQuotient (p ^ m) a) z = c₀ * etaQuotient (p ^ m) b z) ↔
      ∃ (i : Fin 12) (ℓ : ℤ), cor14Weight2Level i ∣ p ^ m ∧ ℓ ≠ 0 ∧
        ∀ z : ℍ, etaQuotient (p ^ m) a z = cor15PaperList i z ^ ℓ := by
  have hpm : 0 < p ^ m := pow_pos hp.pos m
  let mult : Fin 12 → ℤ := ![8, 1, 8, 2, 1, 2, 1, 3, 1, 1, 1, 1]
  have hpow (i : Fin 12) (ℓ : ℤ) (z : ℍ) : cor15PaperList i z ^ ℓ =
      cor15PrimList i z ^ (mult i * ℓ) := by
    rw [cor15PaperList_def, cor15PrimList_def, cor15PaperExp_def, ← etaQuotient_zpow_eq,
      ← _root_.zpow_mul]
  rw [corollary_1_5_repaired hp m a]; constructor
  · rintro ⟨i, t, ht, ℓ, hdvd, hℓ, haeq⟩; have hM := cor14W2Level_pos i
    have ha_eq (u : ℕ) (hu : u ∈ (p ^ m).divisors) :=
      etaQuotient_eq_scale_zpow_exp hM hpm ht hdvd (fun z ↦ cor15PrimList_def i ▸ haeq z) hu
    have ht1 : t = 1 := by
      by_contra hne; have h1 := ha_eq 1 (one_mem_divisors.mpr hpm.ne')
      exact ha1 (by simpa [scaleExp, show ¬ t ∣ 1 from fun hd ↦ hne (Nat.dvd_one.mp hd)] using h1)
    subst ht1; rw [one_mul] at hdvd
    have hord_eq : etaQOrder24 (p ^ m) a = ℓ * etaQOrder24 (cor14Weight2Level i) (cor15PrimExp i) :=
      by rw [etaQOrder24_def, etaQOrder24_def, mul_sum,
          ← sum_subset (Nat.divisors_subset_of_dvd hpm.ne' hdvd) fun u hu hn ↦ by
            rw [ha_eq u hu]; simp [scaleExp, show ¬ u ∣ cor14Weight2Level i from
              fun h ↦ hn (mem_divisors.mpr ⟨h, hM.ne'⟩)]]
         exact sum_congr rfl fun u hu ↦ by
           rw [ha_eq u (Nat.divisors_subset_of_dvd hpm.ne' hdvd hu)]
           simp only [scaleExp, one_dvd, Nat.div_one, dvd_of_mem_divisors hu, and_self, ite_true]
           ring
    rw [hord_eq, show etaQOrder24 (cor14Weight2Level i) (cor15PrimExp i) =
        (![3, 0, 3, 12, 0, 12, 0, 8, 24, 0, 24, 0] : Fin 12 → ℤ) i by
      fin_cases i <;> simp only [etaQOrder24_def, cor14Weight2Level, cor15PrimExp,
        etaExp4_def, etaExp8_def, etaExp16_def] <;> decide] at hint
    obtain ⟨k, hk⟩ := hint
    obtain ⟨ℓ', rfl⟩ : mult i ∣ ℓ := by
      fin_cases i <;> (try exact one_dvd _) <;> exact ⟨k, by norm_num [mult] at hk ⊢; omega⟩
    exact ⟨i, ℓ', hdvd, fun h0 ↦ hℓ (by simp [h0]), fun z ↦ by rw [haeq z, scaleUHP_one, hpow]⟩
  · rintro ⟨i, ℓ, hdvd, hℓ, haeq⟩
    exact ⟨i, 1, Nat.one_pos, mult i * ℓ, by simpa using hdvd,
      mul_ne_zero (by fin_cases i <;> decide) hℓ, fun z ↦ by rw [haeq z, scaleUHP_one, hpow]⟩
private lemma cor15_paper_eq_lvl4_exps {r : ℕ → ℤ} (hr1 : r 1 ≠ 0) {i : Fin 12} {t : ℕ}
    (ht : 0 < t) {ℓ : ℤ}
    (heq : ∀ z : ℍ, etaQuotient 4 r z = cor15PaperList i (scaleUHP t ht z) ^ ℓ) :
    r 1 = ℓ * cor15PaperExp i 1 ∧
      r 2 = ℓ * (if 2 ∣ cor14Weight2Level i then cor15PaperExp i 2 else 0) := by
  have hM := cor14W2Level_pos i; let N := 4 * (t * cor14Weight2Level i)
  have hN : 0 < N := Nat.mul_pos (by decide) (Nat.mul_pos ht hM)
  have huniq (u : ℕ) (hu : u ∈ N.divisors) := etaQuotient_eq_scale_zpow_exp hM hN ht
    (dvd_mul_left _ 4) (fun z ↦ by
      rw [← show etaQuotient 4 r z = etaQuotient N (scaleExp 1 4 r) z by
        simpa only [scaleUHP_one] using etaQuotient_scale_dvd Nat.one_pos (by decide) hN
          (by simp [N]) r z, heq z, cor15PaperList_def]) hu
  have h1 := huniq 1 (one_mem_divisors.mpr hN.ne')
  have ht1 : t = 1 := by
    by_contra hne
    exact hr1 (by simpa [scaleExp, show ¬ t ∣ 1 from fun hd ↦ hne (Nat.dvd_one.mp hd)] using h1)
  subst ht1
  have h2 := huniq 2 (mem_divisors.mpr ⟨dvd_trans (by decide : 2 ∣ 4) (dvd_mul_right 4 _), hN.ne'⟩)
  exact ⟨by simpa [scaleExp] using h1, by simpa [scaleExp] using h2⟩
/-- **Corollary 1.5 Erratum 1**: `(cor15PaperList 1)⁻¹` needs negative exponent `ℓ = -1`. -/
theorem cor15_reciprocal_counterexample : etaQOrder24 4 (etaExp4 2 (-3) 1) = 0 ∧
    (∃ (b : ℕ → ℤ) (c₀ : ℂ), c₀ ≠ 0 ∧
      ∀ z : ℍ, ramanujanDeriv (etaQuotient 4 (etaExp4 2 (-3) 1)) z = c₀ * etaQuotient 4 b z) ∧
    ¬ ∃ (i : Fin 12) (t : ℕ) (ht : 0 < t) (ℓ : ℕ), 0 < ℓ ∧
        ∀ z : ℍ, etaQuotient 4 (etaExp4 2 (-3) 1) z = cor15PaperList i (scaleUHP t ht z) ^ ℓ := by
  refine ⟨by rw [etaQOrder24_def, etaExp4_def]; decide,
    (corollary_1_5_repaired Nat.prime_two 2 (etaExp4 2 (-3) 1)).mpr ⟨1, 1, Nat.one_pos, -1,
      by decide, by omega, fun z ↦ by
        rw [scaleUHP_one, cor15PrimList_def, etaQuotient_zpow_eq]
        exact etaQuotient_div_congr_eq rfl (fun d hd ↦ by
          fin_cases hd <;> simp [cor15PrimExp, etaExp4_def]) z⟩, ?_⟩
  rintro ⟨i, t, ht, ℓ, hℓ, heq⟩
  have ⟨h1, h2⟩ := cor15_paper_eq_lvl4_exps (r := etaExp4 2 (-3) 1) (i := i) (ℓ := (ℓ : ℤ))
    (by simp [etaExp4_def]) ht (fun z ↦ by rw [zpow_natCast]; exact heq z)
  fin_cases i <;> simp only [cor15PaperExp_def, cor14Weight2Level, cor15PrimExp,
    etaExp4_def, etaExp8_def, etaExp16_def] at h1 h2 <;> norm_num at h1 h2 <;> omega
/-- **Corollary 1.5 Erratum 2**: `cor15PrimList 0` is an `8`-th root of `cor15PaperList 0`. -/
theorem cor15_root_counterexample :
    (∃ (b : ℕ → ℤ) (c₀ : ℂ), c₀ ≠ 0 ∧
      ∀ z : ℍ, ramanujanDeriv (cor15PrimList 0) z = c₀ * etaQuotient 4 b z) ∧
    ¬ ∃ (i : Fin 12) (t : ℕ) (ht : 0 < t) (ℓ : ℤ), ℓ ≠ 0 ∧
        ∀ z : ℍ, cor15PrimList 0 z = cor15PaperList i (scaleUHP t ht z) ^ ℓ := by
  refine ⟨(corollary_1_5_repaired Nat.prime_two 2 (cor15PrimExp 0)).mpr ⟨0, 1, Nat.one_pos, 1,
      by decide, one_ne_zero, fun _ ↦ by simp [cor15PrimList_def, cor14Weight2Level]⟩, ?_⟩
  rintro ⟨i, t, ht, ℓ, _, heq⟩
  have ⟨h1, _⟩ := cor15_paper_eq_lvl4_exps (r := cor15PrimExp 0) (i := i) (ℓ := ℓ)
    (by simp [cor15PrimExp, etaExp4_def]) ht
    (fun z ↦ by simpa [cor15PrimList_def, cor14Weight2Level] using heq z)
  fin_cases i <;> simp only [cor15PaperExp_def, cor15PrimExp, etaExp4_def, etaExp8_def,
    etaExp16_def] at h1 <;> norm_num at h1 <;> omega

end Papers.arxiv_2306_10218
