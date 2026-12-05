module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salman Ashraf, "Boundedness of $p$-adic
   Hardy-Hilbert type integral operator on Block spaces", arXiv:2303.11652,
   https://arxiv.org/abs/2303.11652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11652.BlockSpace

/-!
# Dilation Operators on $p$-Adic Central Block Spaces

This module formalizes the dilation operator $(\mathcal{D}_\tau f)(x) = f(\tau x)$ and Theorem
3.1 of `arXiv:2303.11652` under standard Lean axioms, establishing both the sharp
exact operator-norm identity
$\|\mathcal{D}_\tau f\|_{\mathfrak{B}_{r,\alpha}} = \|\tau\|_p^{-(1/r + \alpha)}
\|f\|_{\mathfrak{B}_{r,\alpha}}$
and the paper's stated bound with constant $2$ on $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ and
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$.

## Main declarations

* `Papers.arxiv_2303_11652.padicDilation`, `Papers.arxiv_2303_11652.puncturedDilation`:
  dilation operators $(\mathcal{D}_\tau f)(x) = f(\tau x)$ on $\mathbb{Q}_p$ and
  $\mathbb{Q}_p^*$.
* `Papers.arxiv_2303_11652.isCentralBlock_padicDilation_scaled`: preservation of central
  $(r, \alpha)$-blocks under rescaled dilation
  $\|\tau\|_p^{1/r + \alpha} \mathcal{D}_\tau a$.
* `Papers.arxiv_2303_11652.eCentralBlockNorm_padicDilation`,
  `Papers.arxiv_2303_11652.centralBlockNorm_padicDilation`,
  `Papers.arxiv_2303_11652.centralBlockNorm_padicDilation_le_two_mul`,
  `Papers.arxiv_2303_11652.padicDilationCLM`:
  exact norm scaling, Theorem 3.1 bound with constant $2$, and continuous linear
  operator realization on $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$.
* `Papers.arxiv_2303_11652.ePuncturedCentralBlockNorm_puncturedDilation`,
  `Papers.arxiv_2303_11652.puncturedCentralBlockNorm_puncturedDilation`,
  `Papers.arxiv_2303_11652.puncturedCentralBlockNorm_puncturedDilation_le_two_mul`,
  `Papers.arxiv_2303_11652.puncturedDilationCLM`:
  punctured counterparts on $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$ used in Theorem 3.2.

## Source correspondence

* `main.tex` (Section 3, lines 329--378):
  - Dilation operator (`\label{eq1}`, line 331): `padicDilation`, `puncturedDilation`.
  - Boundedness of dilation operators on block spaces (Theorem 3.1, lines
    337--378): `isCentralBlock_padicDilation_scaled`, `eCentralBlockNorm_padicDilation`,
    `centralBlockNorm_padicDilation`, `centralBlockNorm_padicDilation_le_two_mul`,
    `padicDilationCLM`, `puncturedDilationCLM`.

## Formalization Notes

None for Section 3 dilation estimates; note that the paper's proof of Theorem 3.1
(lines 370--377) establishes $(1 + \varepsilon) \|\tau\|_p^{-(1/r + \alpha)} \|f\|$ for all
$\varepsilon > 0$ (which already yields the sharp constant $1$) before recording the weaker
constant $2$. Both the sharp identity (constant $1$) and the stated inequality with constant $2$
are formalized here.
-/

public section

open Filter MeasureTheory Measure Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2303_11652

open scoped Papers.arxiv_2303_11652

private lemma prime_pos (p : ℕ) [Fact p.Prime] : (0 : ℝ) < p :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

private lemma one_lt_prime_real (p : ℕ) [Fact p.Prime] : (1 : ℝ) < p :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

private lemma padicHaar_centralBall_ne_zero (p : ℕ) [Fact p.Prime] (k : ℤ) :
    padicHaar p (centralBall p k) ≠ 0 := by
  rw [padicHaar_centralBall]
  exact (ENNReal.zpow_pos (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (ENNReal.natCast_ne_top p) k).ne'

private lemma padicHaar_centralBall_ne_top (p : ℕ) [Fact p.Prime] (k : ℤ) :
    padicHaar p (centralBall p k) ≠ ⊤ := by
  rw [padicHaar_centralBall]
  exact ENNReal.zpow_ne_top (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (ENNReal.natCast_ne_top p) k

private lemma nat_rpow_zpow_eq_ofReal (p : ℕ) [Fact p.Prime] (k : ℤ) :
    (p : ℝ≥0∞) ^ k = ENNReal.ofReal ((p : ℝ) ^ k) := by
  rw [← Real.rpow_intCast (p : ℝ) k,
    ← ENNReal.ofReal_rpow_of_pos (prime_pos p), ENNReal.ofReal_natCast, ENNReal.rpow_intCast]

private lemma ae_padicDilation_iff (p : ℕ) [Fact p.Prime] {τ : ℚ_[p]} (hτ : τ ≠ 0)
    {P : ℚ_[p] → Prop} :
    (∀ᵐ x ∂(padicHaar p), P (τ * x)) ↔ ∀ᵐ y ∂(padicHaar p), P y := by
  let e : ℚ_[p] ≃ᵐ ℚ_[p] := (Homeomorph.mulLeft₀ τ hτ).toMeasurableEquiv
  have hc : ENNReal.ofReal ‖τ‖⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (norm_pos_iff.mpr hτ))).ne'
  have : NeZero (ENNReal.ofReal ‖τ‖⁻¹) := ⟨hc⟩
  rw [show (∀ᵐ x ∂(padicHaar p), P (τ * x)) ↔ ∀ᵐ x ∂(padicHaar p), P (e x) from Iff.rfl,
    ← e.measurableEmbedding.ae_map_iff]
  change (∀ᵐ x ∂((padicHaar p).map (τ * ·)), P x) ↔ ∀ᵐ y ∂(padicHaar p), P y
  rw [map_mul_left_padicHaar p hτ]
  simp only [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]

/-! ### Dilation Operators on $\mathbb{Q}_p$ and $\mathbb{Q}_p^*$ -/

section DilationDefs

variable (p : ℕ) [Fact p.Prime]

/-- Dilation operator $(\mathcal{D}_\tau f)(x) = f(\tau x)$ on $\mathbb{Q}_p$. -/
@[expose] noncomputable def padicDilation (τ : ℚ_[p]) (f : ℚ_[p] → ℂ) : ℚ_[p] → ℂ :=
  fun x ↦ f (τ * x)

theorem padicDilation_def (τ : ℚ_[p]) (f : ℚ_[p] → ℂ) :
    padicDilation p τ f = fun x ↦ f (τ * x) := rfl

@[simp, grind =]
theorem padicDilation_apply (τ : ℚ_[p]) (f : ℚ_[p] → ℂ) (x : ℚ_[p]) :
    padicDilation p τ f x = f (τ * x) := rfl

@[simp]
theorem padicDilation_zero_fn (τ : ℚ_[p]) :
    padicDilation p τ (0 : ℚ_[p] → ℂ) = 0 := rfl

@[simp]
theorem padicDilation_add (τ : ℚ_[p]) (f g : ℚ_[p] → ℂ) :
    padicDilation p τ (f + g) = padicDilation p τ f + padicDilation p τ g := rfl

@[simp]
theorem padicDilation_smul {𝕜 : Type*} [SMul 𝕜 ℂ] (τ : ℚ_[p]) (c : 𝕜) (f : ℚ_[p] → ℂ) :
    padicDilation p τ (c • f) = c • padicDilation p τ f := rfl

@[simp]
theorem padicDilation_one (f : ℚ_[p] → ℂ) :
    padicDilation p 1 f = f := by
  ext x; simp

theorem padicDilation_mul (τ₁ τ₂ : ℚ_[p]) (f : ℚ_[p] → ℂ) :
    padicDilation p (τ₁ * τ₂) f = padicDilation p τ₂ (padicDilation p τ₁ f) := by
  ext x; simp [mul_assoc]

@[simp]
theorem padicDilation_inv_padicDilation {τ : ℚ_[p]} (hτ : τ ≠ 0) (f : ℚ_[p] → ℂ) :
    padicDilation p τ⁻¹ (padicDilation p τ f) = f := by
  ext x; simp [mul_inv_cancel_left₀ hτ]

@[simp]
theorem padicDilation_padicDilation_inv {τ : ℚ_[p]} (hτ : τ ≠ 0) (f : ℚ_[p] → ℂ) :
    padicDilation p τ (padicDilation p τ⁻¹ f) = f := by
  ext x; simp [inv_mul_cancel_left₀ hτ]

/-- Punctured dilation operator $(\mathcal{D}_\tau^* g)(x) = g(\tau x)$ on $\mathbb{Q}_p^*$. -/
@[expose] noncomputable def puncturedDilation (τ : PuncturedPadic p) (g : PuncturedPadic p → ℂ) :
    PuncturedPadic p → ℂ :=
  fun x ↦ g ⟨τ.1 * x.1, mul_ne_zero τ.2 x.2⟩

theorem puncturedDilation_def (τ : PuncturedPadic p) (g : PuncturedPadic p → ℂ) :
    puncturedDilation p τ g = fun x ↦ g ⟨τ.1 * x.1, mul_ne_zero τ.2 x.2⟩ := rfl

@[simp, grind =]
theorem puncturedDilation_apply (τ x : PuncturedPadic p) (g : PuncturedPadic p → ℂ) :
    puncturedDilation p τ g x = g ⟨τ.1 * x.1, mul_ne_zero τ.2 x.2⟩ := rfl

@[simp]
theorem puncturedDilation_zero_fn (τ : PuncturedPadic p) :
    puncturedDilation p τ (0 : PuncturedPadic p → ℂ) = 0 := rfl

@[simp]
theorem puncturedDilation_add (τ : PuncturedPadic p) (g₁ g₂ : PuncturedPadic p → ℂ) :
    puncturedDilation p τ (g₁ + g₂) =
      puncturedDilation p τ g₁ + puncturedDilation p τ g₂ := rfl

@[simp]
theorem puncturedDilation_smul {𝕜 : Type*} [SMul 𝕜 ℂ]
    (τ : PuncturedPadic p) (c : 𝕜) (g : PuncturedPadic p → ℂ) :
    puncturedDilation p τ (c • g) = c • puncturedDilation p τ g := rfl

/-- Restriction to $\mathbb{Q}_p^*$ intertwines `padicDilation` and `puncturedDilation`. -/
@[simp, grind =]
theorem restrictPunctured_padicDilation (τ : PuncturedPadic p) (f : ℚ_[p] → ℂ) :
    restrictPunctured p (padicDilation p τ.1 f) =
      puncturedDilation p τ (restrictPunctured p f) := rfl

/-- Extension by zero intertwines `puncturedDilation` and `padicDilation`. -/
@[simp, grind =]
theorem extendPuncturedZero_puncturedDilation
    (τ : PuncturedPadic p) (g : PuncturedPadic p → ℂ) :
    extendPuncturedZero p (puncturedDilation p τ g) =
      padicDilation p τ.1 (extendPuncturedZero p g) := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  · have hτx : τ.1 * x ≠ 0 := mul_ne_zero τ.2 hx
    rw [extendPuncturedZero_coe p _ ⟨x, hx⟩, puncturedDilation_apply,
      padicDilation_apply, extendPuncturedZero_coe p _ ⟨τ.1 * x, hτx⟩]

end DilationDefs

/-! ### Dilation Scaling on $L^r(\mathbb{Q}_p)$, Blocks, and
$\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ -/

section DilationNorm

variable (p : ℕ) [Fact p.Prime]

private lemma aestronglyMeasurable_padicDilation_of_ne_zero {τ : ℚ_[p]} (hτ : τ ≠ 0)
    {f : ℚ_[p] → ℂ} (hf : AEStronglyMeasurable f (padicHaar p)) :
    AEStronglyMeasurable (padicDilation p τ f) (padicHaar p) := by
  let e : ℚ_[p] ≃ᵐ ℚ_[p] := (Homeomorph.mulLeft₀ τ hτ).toMeasurableEquiv
  have hmp : MeasurePreserving e (padicHaar p) ((padicHaar p).map (τ * ·)) :=
    ⟨e.measurable, rfl⟩
  have hf_map : AEStronglyMeasurable f ((padicHaar p).map (τ * ·)) := by
    rw [map_mul_left_padicHaar p hτ]
    exact hf.smul_measure _
  exact (hmp.aestronglyMeasurable_comp_iff e.measurableEmbedding).mpr hf_map

/-- `AEStronglyMeasurable` invariance under nonzero dilation on $\mathbb{Q}_p$. -/
theorem aestronglyMeasurable_padicDilation_iff {τ : ℚ_[p]} (hτ : τ ≠ 0) {f : ℚ_[p] → ℂ} :
    AEStronglyMeasurable (padicDilation p τ f) (padicHaar p) ↔
      AEStronglyMeasurable f (padicHaar p) := by
  refine ⟨fun h ↦ ?_, aestronglyMeasurable_padicDilation_of_ne_zero p hτ⟩
  have hinv := aestronglyMeasurable_padicDilation_of_ne_zero p (inv_ne_zero hτ) h
  rwa [padicDilation_inv_padicDilation p hτ f] at hinv

/-- Extended $L^r(\mathbb{Q}_p)$ scaling identity
$\|\mathcal{D}_\tau f\|_{L^r(\mathbb{Q}_p)} = \|\tau\|_p^{-1/r} \|f\|_{L^r(\mathbb{Q}_p)}$
for $\tau \ne 0$ and $0 < r$. -/
theorem eLpNorm_padicDilation {τ : ℚ_[p]} (hτ : τ ≠ 0) {r : ℝ} (hr : 0 < r) (f : ℚ_[p] → ℂ) :
    eLpNorm (padicDilation p τ f) (ENNReal.ofReal r) (padicHaar p) =
      ENNReal.ofReal (‖τ‖ ^ (-1 / r)) * eLpNorm f (ENNReal.ofReal r) (padicHaar p) := by
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hr_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  let e : ℚ_[p] ≃ᵐ ℚ_[p] := (Homeomorph.mulLeft₀ τ hτ).toMeasurableEquiv
  have heq : eLpNorm (padicDilation p τ f) (ENNReal.ofReal r) (padicHaar p) =
      eLpNorm f (ENNReal.ofReal r) ((padicHaar p).map (τ * ·)) := by
    change eLpNorm (f ∘ e) (ENNReal.ofReal r) (padicHaar p) =
      eLpNorm f (ENNReal.ofReal r) ((padicHaar p).map e)
    exact (e.measurableEmbedding.eLpNorm_map_measure).symm
  rw [heq, map_mul_left_padicHaar p hτ,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top hr_ne0 hr_top, smul_eq_mul,
    one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le]
  congr 1
  have hτ_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
  rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hτ_pos)]
  refine congrArg ENNReal.ofReal ?_
  rw [Real.inv_rpow hτ_pos.le, ← Real.rpow_neg hτ_pos.le, neg_div, one_div]

/-- Rescaled dilation $\|\tau\|_p^{1/r + \alpha} \mathcal{D}_\tau a$ maps central
$(r, \alpha)$-blocks to central $(r, \alpha)$-blocks for every $\tau \ne 0$ and $r > 0$. -/
theorem isCentralBlock_padicDilation_scaled {τ : ℚ_[p]} (hτ : τ ≠ 0) {r : ℝ} (hr : 0 < r)
    (α : ℝ) {a : ℚ_[p] → ℂ} (ha : IsCentralBlock p r α a) :
    IsCentralBlock p r α ((((‖τ‖ ^ (1 / r + α) : ℝ) : ℂ)) • padicDilation p τ a) := by
  rcases ha with ⟨hmeas, n, hsupp, hnorm⟩
  have hτ_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
  let m : ℤ := -τ.valuation
  have hτ_norm : ‖τ‖ = (p : ℝ) ^ m := Padic.norm_eq_zpow_neg_valuation hτ
  refine ⟨((aestronglyMeasurable_padicDilation_iff p hτ).mpr hmeas).const_smul _,
    n - m, fun x hx ↦ ?_, ?_⟩
  · rw [Function.mem_support] at hx
    have hτx : a (τ * x) ≠ 0 := by
      intro h0
      exact hx (by simp [h0])
    have hmem : ‖τ * x‖ ≤ (p : ℝ) ^ n :=
      (mem_centralBall_iff p).mp (hsupp (Function.mem_support.mpr hτx))
    rw [mem_centralBall_iff]
    rw [norm_mul, hτ_norm] at hmem
    have hp_pos : (0 : ℝ) < p := prime_pos p
    have hm_pos : (0 : ℝ) < (p : ℝ) ^ m := zpow_pos hp_pos m
    calc ‖x‖ = ((p : ℝ) ^ m)⁻¹ * ((p : ℝ) ^ m * ‖x‖) := by
          rw [inv_mul_cancel_left₀ hm_pos.ne']
      _ ≤ ((p : ℝ) ^ m)⁻¹ * (p : ℝ) ^ n := mul_le_mul_of_nonneg_left hmem (by positivity)
      _ = (p : ℝ) ^ (n - m) := by
          rw [← zpow_neg, ← zpow_add₀ hp_pos.ne', neg_add_eq_sub]
  · set c : ℝ := ‖τ‖ ^ (1 / r + α)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos hτ_pos _
    have hc_enorm : ‖(c : ℂ)‖ₑ = ENNReal.ofReal c := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    calc eLpNorm ((((c : ℝ) : ℂ)) • padicDilation p τ a) (ENNReal.ofReal r) (padicHaar p)
      _ = ‖(c : ℂ)‖ₑ * eLpNorm (padicDilation p τ a) (ENNReal.ofReal r) (padicHaar p) :=
          eLpNorm_const_smul (c := ((c : ℝ) : ℂ)) _ _ _
      _ = ENNReal.ofReal c * (ENNReal.ofReal (‖τ‖ ^ (-1 / r)) *
            eLpNorm a (ENNReal.ofReal r) (padicHaar p)) := by
          rw [hc_enorm, eLpNorm_padicDilation p hτ hr a]
      _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (‖τ‖ ^ (-1 / r)) *
            (padicHaar p (centralBall p n)) ^ (-α)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnorm (by positivity)) (by positivity)
      _ = (padicHaar p (centralBall p (n - m))) ^ (-α) := by
          rw [padicHaar_centralBall, padicHaar_centralBall,
            nat_rpow_zpow_eq_ofReal p n, nat_rpow_zpow_eq_ofReal p (n - m),
            ENNReal.ofReal_rpow_of_pos (zpow_pos (prime_pos p) n),
            ENNReal.ofReal_rpow_of_pos (zpow_pos (prime_pos p) (n - m)),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc_pos.le]
          refine congrArg ENNReal.ofReal ?_
          have hp_pos : (0 : ℝ) < p := prime_pos p
          rw [← Real.rpow_intCast (p : ℝ) n, ← Real.rpow_intCast (p : ℝ) (n - m),
            ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le]
          dsimp only [c]
          rw [hτ_norm, ← Real.rpow_intCast (p : ℝ) m, ← Real.rpow_mul hp_pos.le,
            ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]
          refine congrArg (Real.rpow (p : ℝ)) ?_
          push_cast
          ring

/-- Exact extended block norm scaling under nonzero dilation:
$\|\mathcal{D}_\tau f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)}^e =
\|\tau\|_p^{-(1/r + \alpha)} \|f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)}^e$. -/
theorem eCentralBlockNorm_padicDilation {τ : ℚ_[p]} (hτ : τ ≠ 0) {r : ℝ} (hr : 0 < r)
    (α : ℝ) (f : ℚ_[p] → ℂ) :
    eCentralBlockNorm p r α (padicDilation p τ f) =
      ENNReal.ofReal (‖τ‖ ^ (-(1 / r + α))) * eCentralBlockNorm p r α f := by
  have hτ_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
  have h_le (σ : ℚ_[p]) (hσ : σ ≠ 0) (g : ℚ_[p] → ℂ) :
      eCentralBlockNorm p r α (padicDilation p σ g) ≤
        ENNReal.ofReal (‖σ‖ ^ (-(1 / r + α))) * eCentralBlockNorm p r α g := by
    have hσ_pos : 0 < ‖σ‖ := norm_pos_iff.mpr hσ
    have hc0 : ENNReal.ofReal (‖σ‖ ^ (-(1 / r + α))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hσ_pos _)).ne'
    refine le_mul_eCentralBlockNorm_of_forall_decomp p hc0 ENNReal.ofReal_ne_top
      fun lam a hdec ↦ ?_
    set s₁ : ℝ := ‖σ‖ ^ (-(1 / r + α))
    set s₂ : ℝ := ‖σ‖ ^ (1 / r + α)
    have hs₁_pos : 0 < s₁ := Real.rpow_pos_of_pos hσ_pos _
    have hs₂_pos : 0 < s₂ := Real.rpow_pos_of_pos hσ_pos _
    have hs₁₂ : s₁ * s₂ = 1 := by
      dsimp only [s₁, s₂]
      rw [← Real.rpow_add hσ_pos, neg_add_cancel, Real.rpow_zero]
    let γ : ℕ → ℂ := fun k ↦ ((s₁ : ℝ) : ℂ) * lam k
    let b : ℕ → ℚ_[p] → ℂ := fun k ↦ ((s₂ : ℝ) : ℂ) • padicDilation p σ (a k)
    have hdec' : IsCentralBlockDecomp p r α (padicDilation p σ g) γ b := by
      refine ⟨?_, fun k ↦ isCentralBlock_padicDilation_scaled p hσ hr α (hdec.2.1 k), ?_⟩
      · have hnorm_γ : (fun k ↦ ‖γ k‖) = fun k ↦ s₁ * ‖lam k‖ := by
          ext k
          simp only [γ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs₁_pos.le]
        rw [hnorm_γ]
        exact hdec.1.mul_left s₁
      · filter_upwards [(ae_padicDilation_iff p hσ).mpr hdec.2.2] with x hx
        refine hx.congr_fun fun k ↦ ?_
        dsimp only [γ, b]
        change (((s₁ : ℝ) : ℂ) * lam k) • (((s₂ : ℝ) : ℂ) • a k (σ * x)) = lam k • a k (σ * x)
        rw [smul_eq_mul, smul_eq_mul, smul_eq_mul,
          show ((s₁ : ℝ) : ℂ) * lam k * (((s₂ : ℝ) : ℂ) * a k (σ * x)) =
            (((s₁ : ℝ) : ℂ) * ((s₂ : ℝ) : ℂ)) * (lam k * a k (σ * x)) by ring,
          ← Complex.ofReal_mul, hs₁₂, Complex.ofReal_one, one_mul]
    refine (eCentralBlockNorm_le_of_isCentralBlockDecomp p hdec').trans ?_
    have hγ_enorm : ∀ k : ℕ, ‖γ k‖ₑ = ENNReal.ofReal s₁ * ‖lam k‖ₑ := by
      intro k
      dsimp only [γ]
      rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hs₁_pos.le]
    simp_rw [hγ_enorm, ENNReal.tsum_mul_left]
    rfl
  refine le_antisymm (h_le τ hτ f) ?_
  have hinv := h_le τ⁻¹ (inv_ne_zero hτ) (padicDilation p τ f)
  rw [padicDilation_inv_padicDilation p hτ f] at hinv
  have hτ_inv_rpow : ‖τ⁻¹‖ ^ (-(1 / r + α)) = (‖τ‖ ^ (-(1 / r + α)))⁻¹ := by
    rw [norm_inv, Real.inv_rpow hτ_pos.le]
  calc ENNReal.ofReal (‖τ‖ ^ (-(1 / r + α))) * eCentralBlockNorm p r α f
    _ ≤ ENNReal.ofReal (‖τ‖ ^ (-(1 / r + α))) *
          (ENNReal.ofReal (‖τ⁻¹‖ ^ (-(1 / r + α))) *
            eCentralBlockNorm p r α (padicDilation p τ f)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (ENNReal.ofReal (‖τ‖ ^ (-(1 / r + α))) *
          ENNReal.ofReal ((‖τ‖ ^ (-(1 / r + α)))⁻¹)) *
          eCentralBlockNorm p r α (padicDilation p τ f) := by
        rw [hτ_inv_rpow, mul_assoc]
    _ = eCentralBlockNorm p r α (padicDilation p τ f) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hτ_pos.le _),
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hτ_pos _).ne',
          ENNReal.ofReal_one, one_mul]

/-- Exact real block norm scaling under nonzero dilation:
$\|\mathcal{D}_\tau f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)} =
\|\tau\|_p^{-(1/r + \alpha)} \|f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)}$. -/
theorem centralBlockNorm_padicDilation {τ : ℚ_[p]} (hτ : τ ≠ 0) {r : ℝ} (hr : 0 < r)
    (α : ℝ) (f : ℚ_[p] → ℂ) :
    centralBlockNorm p r α (padicDilation p τ f) =
      ‖τ‖ ^ (-(1 / r + α)) * centralBlockNorm p r α f := by
  have hτ_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
  rw [centralBlockNorm_def, eCentralBlockNorm_padicDilation p hτ hr α f,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hτ_pos.le _),
    ← centralBlockNorm_def]

/-- **Theorem 3.1 on $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$:**
for $1 < r < \infty$, $\alpha > 0$, $\tau \ne 0$, and $f \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$,
$$\|\mathcal{D}_\tau f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)} \le
2 \|\tau\|_p^{-(1/r + \alpha)} \|f\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)}.$$ -/
theorem centralBlockNorm_padicDilation_le_two_mul {τ : ℚ_[p]} (hτ : τ ≠ 0)
    {r α : ℝ} (hr : 1 < r) (_hα : 0 < α) (f : ℚ_[p] → ℂ) :
    centralBlockNorm p r α (padicDilation p τ f) ≤
      2 * ‖τ‖ ^ (-(1 / r + α)) * centralBlockNorm p r α f := by
  have hτ_pos : 0 < ‖τ‖ := norm_pos_iff.mpr hτ
  rw [centralBlockNorm_padicDilation p hτ (zero_lt_one.trans hr) α f]
  have hnonneg : 0 ≤ ‖τ‖ ^ (-(1 / r + α)) * centralBlockNorm p r α f :=
    mul_nonneg (Real.rpow_nonneg hτ_pos.le _) ENNReal.toReal_nonneg
  linarith

/-- Membership invariance of $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ under nonzero dilation. -/
theorem memCentralBlock_padicDilation {τ : ℚ_[p]} (hτ : τ ≠ 0) {r : ℝ} (hr : 0 < r)
    (α : ℝ) {f : ℚ_[p] → ℂ} (hf : MemCentralBlock p r α f) :
    MemCentralBlock p r α (padicDilation p τ f) := by
  refine ⟨(aestronglyMeasurable_padicDilation_iff p hτ).mpr hf.1, ?_⟩
  rw [eCentralBlockNorm_padicDilation p hτ hr α f]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2

/-- Exact extended block norm scaling on $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$ under
punctured dilation $\mathcal{D}_\tau^*$. -/
theorem ePuncturedCentralBlockNorm_puncturedDilation (τ : PuncturedPadic p)
    {r : ℝ} (hr : 0 < r) (α : ℝ) (g : PuncturedPadic p → ℂ) :
    ePuncturedCentralBlockNorm p r α (puncturedDilation p τ g) =
      ENNReal.ofReal (‖τ.1‖ ^ (-(1 / r + α))) * ePuncturedCentralBlockNorm p r α g := by
  rw [← eCentralBlockNorm_extendPuncturedZero p r α (puncturedDilation p τ g),
    ← eCentralBlockNorm_extendPuncturedZero p r α g,
    extendPuncturedZero_puncturedDilation,
    eCentralBlockNorm_padicDilation p τ.2 hr α (extendPuncturedZero p g)]

/-- Exact real block norm scaling on $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$ under
punctured dilation $\mathcal{D}_\tau^*$. -/
theorem puncturedCentralBlockNorm_puncturedDilation (τ : PuncturedPadic p)
    {r : ℝ} (hr : 0 < r) (α : ℝ) (g : PuncturedPadic p → ℂ) :
    puncturedCentralBlockNorm p r α (puncturedDilation p τ g) =
      ‖τ.1‖ ^ (-(1 / r + α)) * puncturedCentralBlockNorm p r α g := by
  have hτ_pos : 0 < ‖τ.1‖ := norm_pos_iff.mpr τ.2
  rw [puncturedCentralBlockNorm_def,
    ePuncturedCentralBlockNorm_puncturedDilation p τ hr α g,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hτ_pos.le _),
    ← puncturedCentralBlockNorm_def]

/-- **Theorem 3.1 on $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$:**
for $1 < r < \infty$, $\alpha > 0$, $\tau \in \mathbb{Q}_p^*$, and
$g \in \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$,
$$\|\mathcal{D}_\tau^* g\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)} \le
2 \|\tau\|_p^{-(1/r + \alpha)} \|g\|_{\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)}.$$ -/
theorem puncturedCentralBlockNorm_puncturedDilation_le_two_mul (τ : PuncturedPadic p)
    {r α : ℝ} (hr : 1 < r) (_hα : 0 < α) (g : PuncturedPadic p → ℂ) :
    puncturedCentralBlockNorm p r α (puncturedDilation p τ g) ≤
      2 * ‖τ.1‖ ^ (-(1 / r + α)) * puncturedCentralBlockNorm p r α g := by
  have hτ_pos : 0 < ‖τ.1‖ := norm_pos_iff.mpr τ.2
  rw [puncturedCentralBlockNorm_puncturedDilation p τ (zero_lt_one.trans hr) α g]
  have hnonneg : 0 ≤ ‖τ.1‖ ^ (-(1 / r + α)) * puncturedCentralBlockNorm p r α g :=
    mul_nonneg (Real.rpow_nonneg hτ_pos.le _) ENNReal.toReal_nonneg
  linarith

/-- Membership invariance of $\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$ under punctured dilation. -/
theorem memPuncturedCentralBlock_puncturedDilation (τ : PuncturedPadic p)
    {r : ℝ} (hr : 0 < r) (α : ℝ) {g : PuncturedPadic p → ℂ}
    (hg : MemPuncturedCentralBlock p r α g) :
    MemPuncturedCentralBlock p r α (puncturedDilation p τ g) := by
  have hf : MemCentralBlock p r α (extendPuncturedZero p g) :=
    ⟨(aestronglyMeasurable_extendPuncturedZero_iff p).mpr hg.1,
      by rw [eCentralBlockNorm_extendPuncturedZero]; exact hg.2⟩
  have hfd := memCentralBlock_padicDilation p τ.2 hr α hf
  rw [← extendPuncturedZero_puncturedDilation] at hfd
  exact ⟨(aestronglyMeasurable_extendPuncturedZero_iff p).mp hfd.1,
    by rw [← eCentralBlockNorm_extendPuncturedZero]; exact hfd.2⟩

end DilationNorm

/-! ### Bounded Linear Dilation Operators on Banach Block Spaces -/

section DilationOperators

variable (p : ℕ) [Fact p.Prime] (r α : ℝ) [Fact (1 ≤ r)] [Fact (0 ≤ α)]

omit [Fact (0 ≤ α)] in
private lemma memCentralBlock_padicDilation_toAEEqFun {τ : ℚ_[p]} (hτ : τ ≠ 0)
    (u : CentralBlockSpace p r α) :
    MemCentralBlock p r α (padicDilation p τ u.toAEEqFun) :=
  memCentralBlock_padicDilation p hτ (zero_lt_one.trans_le Fact.out) α
    ⟨u.toAEEqFun.aestronglyMeasurable, u.mem⟩

omit [Fact (0 ≤ α)] in
private noncomputable def padicDilationOfFn {τ : ℚ_[p]} (hτ : τ ≠ 0)
    (u : CentralBlockSpace p r α) : CentralBlockSpace p r α :=
  CentralBlockSpace.ofFn (padicDilation p τ u.toAEEqFun)
    (memCentralBlock_padicDilation_toAEEqFun p r α hτ u)

omit [Fact (0 ≤ α)] in
private lemma padicDilationOfFn_add {τ : ℚ_[p]} (hτ : τ ≠ 0)
    (u₁ u₂ : CentralBlockSpace p r α) :
    padicDilationOfFn p r α hτ (u₁ + u₂) =
      padicDilationOfFn p r α hτ u₁ + padicDilationOfFn p r α hτ u₂ := by
  refine CentralBlockSpace.ext (AEEqFun.ext ?_)
  have hae_add : ∀ᵐ x ∂(padicHaar p),
      (u₁.toAEEqFun + u₂.toAEEqFun) (τ * x) =
        u₁.toAEEqFun (τ * x) + u₂.toAEEqFun (τ * x) := by
    refine (ae_padicDilation_iff p hτ
      (P := fun y ↦ (u₁.toAEEqFun + u₂.toAEEqFun) y = u₁.toAEEqFun y + u₂.toAEEqFun y)).mpr ?_
    filter_upwards [AEEqFun.coeFn_add u₁.toAEEqFun u₂.toAEEqFun] with y hy
    exact hy
  filter_upwards [CentralBlockSpace.coeFn_ofFn (padicDilation p τ (u₁ + u₂).toAEEqFun)
      (memCentralBlock_padicDilation_toAEEqFun p r α hτ (u₁ + u₂)),
    AEEqFun.coeFn_add
      (CentralBlockSpace.ofFn (padicDilation p τ u₁.toAEEqFun)
        (memCentralBlock_padicDilation_toAEEqFun p r α hτ u₁)).toAEEqFun
      (CentralBlockSpace.ofFn (padicDilation p τ u₂.toAEEqFun)
        (memCentralBlock_padicDilation_toAEEqFun p r α hτ u₂)).toAEEqFun,
    CentralBlockSpace.coeFn_ofFn (padicDilation p τ u₁.toAEEqFun)
      (memCentralBlock_padicDilation_toAEEqFun p r α hτ u₁),
    CentralBlockSpace.coeFn_ofFn (padicDilation p τ u₂.toAEEqFun)
      (memCentralBlock_padicDilation_toAEEqFun p r α hτ u₂),
    hae_add] with x h1 h2 h3 h4 h5
  change (padicDilationOfFn p r α hτ (u₁ + u₂)).toAEEqFun x =
    ((padicDilationOfFn p r α hτ u₁).toAEEqFun + (padicDilationOfFn p r α hτ u₂).toAEEqFun) x
  dsimp only [padicDilationOfFn]
  rw [h1, padicDilation_apply, CentralBlockSpace.toAEEqFun_add, h5, h2, Pi.add_apply, h3, h4,
    padicDilation_apply, padicDilation_apply]

omit [Fact (0 ≤ α)] in
private lemma padicDilationOfFn_smul {τ : ℚ_[p]} (hτ : τ ≠ 0)
    (c : ℂ) (u : CentralBlockSpace p r α) :
    padicDilationOfFn p r α hτ (c • u) =
      c • padicDilationOfFn p r α hτ u := by
  refine CentralBlockSpace.ext (AEEqFun.ext ?_)
  have hae_smul : ∀ᵐ x ∂(padicHaar p),
      (c • u.toAEEqFun) (τ * x) = c • u.toAEEqFun (τ * x) := by
    refine (ae_padicDilation_iff p hτ
      (P := fun y ↦ (c • u.toAEEqFun) y = c • u.toAEEqFun y)).mpr ?_
    filter_upwards [AEEqFun.coeFn_smul c u.toAEEqFun] with y hy
    exact hy
  filter_upwards [CentralBlockSpace.coeFn_ofFn (padicDilation p τ (c • u).toAEEqFun)
      (memCentralBlock_padicDilation_toAEEqFun p r α hτ (c • u)),
    AEEqFun.coeFn_smul c
      (CentralBlockSpace.ofFn (padicDilation p τ u.toAEEqFun)
        (memCentralBlock_padicDilation_toAEEqFun p r α hτ u)).toAEEqFun,
    CentralBlockSpace.coeFn_ofFn (padicDilation p τ u.toAEEqFun)
      (memCentralBlock_padicDilation_toAEEqFun p r α hτ u),
    hae_smul] with x h1 h2 h3 h4
  change (padicDilationOfFn p r α hτ (c • u)).toAEEqFun x =
    (c • (padicDilationOfFn p r α hτ u).toAEEqFun) x
  dsimp only [padicDilationOfFn]
  rw [h1, padicDilation_apply, CentralBlockSpace.toAEEqFun_smul, h4, h2, Pi.smul_apply, h3,
    padicDilation_apply]

/-- Continuous linear dilation operator
$\mathcal{D}_\tau : \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p) \toL[\mathbb{C}]
\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p)$ for $\tau \ne 0$. -/
noncomputable def padicDilationCLM {τ : ℚ_[p]} (hτ : τ ≠ 0) :
    CentralBlockSpace p r α →L[ℂ] CentralBlockSpace p r α :=
  LinearMap.mkContinuous
    { toFun := padicDilationOfFn p r α hτ
      map_add' := padicDilationOfFn_add p r α hτ
      map_smul' := padicDilationOfFn_smul p r α hτ }
    (‖τ‖ ^ (-(1 / r + α))) fun u ↦ by
      change ‖CentralBlockSpace.ofFn (padicDilation p τ u.toAEEqFun)
        (memCentralBlock_padicDilation_toAEEqFun p r α hτ u)‖ ≤ _
      rw [CentralBlockSpace.norm_ofFn,
        centralBlockNorm_padicDilation p hτ (zero_lt_one.trans_le Fact.out) α u.toAEEqFun,
        CentralBlockSpace.norm_def, centralBlockNorm_def]

/-- Exact norm of `padicDilationCLM p r α hτ u`. -/
@[simp, grind =]
theorem norm_padicDilationCLM_apply {τ : ℚ_[p]} (hτ : τ ≠ 0)
    (u : CentralBlockSpace p r α) :
    ‖padicDilationCLM p r α hτ u‖ = ‖τ‖ ^ (-(1 / r + α)) * ‖u‖ := by
  change ‖CentralBlockSpace.ofFn (padicDilation p τ u.toAEEqFun)
    (memCentralBlock_padicDilation_toAEEqFun p r α hτ u)‖ = _
  rw [CentralBlockSpace.norm_ofFn,
    centralBlockNorm_padicDilation p hτ (zero_lt_one.trans_le Fact.out) α u.toAEEqFun,
    CentralBlockSpace.norm_def, centralBlockNorm_def]

/-- Theorem 3.1 on `CentralBlockSpace p r α`. -/
theorem norm_padicDilationCLM_apply_le_two_mul {τ : ℚ_[p]} (hτ : τ ≠ 0)
    (u : CentralBlockSpace p r α) :
    ‖padicDilationCLM p r α hτ u‖ ≤ 2 * ‖τ‖ ^ (-(1 / r + α)) * ‖u‖ := by
  rw [norm_padicDilationCLM_apply]
  have hnonneg : 0 ≤ ‖τ‖ ^ (-(1 / r + α)) * ‖u‖ :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg τ) _) (norm_nonneg u)
  linarith

/-- Operator norm bound `‖padicDilationCLM p r α hτ‖ ≤ ‖τ‖ ^ (-(1 / r + α))`. -/
theorem norm_padicDilationCLM_le {τ : ℚ_[p]} (hτ : τ ≠ 0) :
    ‖padicDilationCLM p r α hτ‖ ≤ ‖τ‖ ^ (-(1 / r + α)) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg (norm_nonneg τ) _) _

/-- Continuous linear dilation operator
$\mathcal{D}_\tau^* : \mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*) \toL[\mathbb{C}]
\mathfrak{B}_{r,\alpha}(\mathbb{Q}_p^*)$ for $\tau \in \mathbb{Q}_p^*$. -/
noncomputable def puncturedDilationCLM (τ : PuncturedPadic p) :
    PuncturedCentralBlockSpace p r α →L[ℂ] PuncturedCentralBlockSpace p r α :=
  let e := centralBlockLinearIsometryEquivPunctured p r α
  (e.toContinuousLinearEquiv : CentralBlockSpace p r α →L[ℂ] PuncturedCentralBlockSpace p r α).comp
    ((padicDilationCLM p r α τ.2).comp
      (e.symm.toContinuousLinearEquiv :
        PuncturedCentralBlockSpace p r α →L[ℂ] CentralBlockSpace p r α))

/-- Exact norm of `puncturedDilationCLM p r α τ v`. -/
@[simp, grind =]
theorem norm_puncturedDilationCLM_apply (τ : PuncturedPadic p)
    (v : PuncturedCentralBlockSpace p r α) :
    ‖puncturedDilationCLM p r α τ v‖ = ‖τ.1‖ ^ (-(1 / r + α)) * ‖v‖ := by
  let e := centralBlockLinearIsometryEquivPunctured p r α
  change ‖e (padicDilationCLM p r α τ.2 (e.symm v))‖ = _
  rw [e.norm_map, norm_padicDilationCLM_apply, e.symm.norm_map]

/-- Theorem 3.1 on `PuncturedCentralBlockSpace p r α`. -/
theorem norm_puncturedDilationCLM_apply_le_two_mul (τ : PuncturedPadic p)
    (v : PuncturedCentralBlockSpace p r α) :
    ‖puncturedDilationCLM p r α τ v‖ ≤ 2 * ‖τ.1‖ ^ (-(1 / r + α)) * ‖v‖ := by
  rw [norm_puncturedDilationCLM_apply]
  have hnonneg : 0 ≤ ‖τ.1‖ ^ (-(1 / r + α)) * ‖v‖ :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg τ.1) _) (norm_nonneg v)
  linarith

/-- Operator norm bound `‖puncturedDilationCLM p r α τ‖ ≤ ‖τ.1‖ ^ (-(1 / r + α))`. -/
theorem norm_puncturedDilationCLM_le (τ : PuncturedPadic p) :
    ‖puncturedDilationCLM p r α τ‖ ≤ ‖τ.1‖ ^ (-(1 / r + α)) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (norm_nonneg τ.1) _) fun v ↦ ?_
  rw [norm_puncturedDilationCLM_apply]

/-- Almost-everywhere congruence between `puncturedDilationCLM p r α τ v` and
`puncturedDilation p τ v.toAEEqFun`. -/
theorem puncturedDilationCLM_coeFn_ae (τ : PuncturedPadic p)
    (v : PuncturedCentralBlockSpace p r α) :
    ((puncturedDilationCLM p r α τ v).toAEEqFun : PuncturedPadic p → ℂ) =ᵐ[puncturedHaar p]
      puncturedDilation p τ v.toAEEqFun := by
  let e := centralBlockLinearIsometryEquivPunctured p r α
  let u : CentralBlockSpace p r α := e.symm v
  let w : CentralBlockSpace p r α := padicDilationCLM p r α τ.2 u
  have hu : (u.toAEEqFun : ℚ_[p] → ℂ) =ᵐ[padicHaar p] extendPuncturedZero p v.toAEEqFun :=
    CentralBlockSpace.coeFn_ofFn (extendPuncturedZero p v.toAEEqFun)
      (memCentralBlock_extend_toAEEqFun p v)
  have hw : (w.toAEEqFun : ℚ_[p] → ℂ) =ᵐ[padicHaar p] padicDilation p τ.1 u.toAEEqFun :=
    CentralBlockSpace.coeFn_ofFn (padicDilation p τ.1 u.toAEEqFun)
      (memCentralBlock_padicDilation_toAEEqFun p r α τ.2 u)
  have hu_dil : ∀ᵐ x ∂(padicHaar p),
      u.toAEEqFun (τ.1 * x) = extendPuncturedZero p v.toAEEqFun (τ.1 * x) :=
    (ae_padicDilation_iff p τ.2
      (P := fun y ↦ u.toAEEqFun y = extendPuncturedZero p v.toAEEqFun y)).mpr hu
  have hew : ((e w).toAEEqFun : PuncturedPadic p → ℂ) =ᵐ[puncturedHaar p]
      restrictPunctured p w.toAEEqFun :=
    PuncturedCentralBlockSpace.coeFn_ofFn (restrictPunctured p w.toAEEqFun)
      (memPuncturedCentralBlock_restrict_toAEEqFun p w)
  filter_upwards [hew, (ae_puncturedHaar_iff p).mpr hw,
    (ae_puncturedHaar_iff p).mpr hu_dil] with x h1 h2 h3
  change (e w).toAEEqFun x = puncturedDilation p τ v.toAEEqFun x
  rw [h1, restrictPunctured_apply, h2, padicDilation_apply, h3,
    extendPuncturedZero_coe p v.toAEEqFun ⟨τ.1 * x.1, mul_ne_zero τ.2 x.2⟩,
    puncturedDilation_apply]

end DilationOperators

end Papers.arxiv_2303_11652
