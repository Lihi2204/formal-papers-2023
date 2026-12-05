module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tijana Levajkovic, Stevan Pilipovic, Dora
   Selesi, Milica Zigic, "Stochastic evolution equations with Wick-analytic nonlinearities",
   arXiv:2303.07348, https://arxiv.org/abs/2303.07348, DOI:
   https://doi.org/10.1080/17442508.2024.2347844. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07348.HidaSpace

/-!
# Banach-Valued Weighted Hida Spaces and Wick Multiplication Closure

Formalization of Banach-space-valued weighted Hida spaces `X ⊗ (FS)_{-r, -p}`, the Wick
product `f ◇ g`, Wick powers `f^◇n`, and closedness of `(FS)'` and `X ⊗ (FS)'` under Wick
multiplication (Theorem 1.1 `\label{wickclose}` and Corollary 1.1 `\label{wick power}`) of
Levajković, Pilipović, Seleši, and Žigić, *Stochastic evolution equations with Wick-analytic
nonlinearities* (`arXiv:2303.07348`).

All proofs use standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_07348

open Filter MeasureTheory Set Topology
open scoped NNReal

/-! ### 1. Banach-space-valued weighted Hida spaces `X ⊗ (FS)_{-r, -p}` -/

section BanachHidaDistSpace

/-- Membership predicate for the Banach-valued weighted Hida space `X ⊗ (FS)_{-r, -p}`. -/
def InBanachHidaDist {X : Type*} [NormedAddCommGroup X] (r p : ℝ)
    (f : (ℕ →₀ ℕ) → X) : Prop :=
  Summable fun α : ℕ →₀ ℕ ↦ ‖f α‖ ^ 2 * hidaDualWeight r p α

theorem inBanachHidaDist_def {X : Type*} [NormedAddCommGroup X] :
    InBanachHidaDist (X := X) = fun r p f ↦
      Summable fun α : ℕ →₀ ℕ ↦ ‖f α‖ ^ 2 * hidaDualWeight r p α := (rfl)

@[simp]
theorem inBanachHidaDist_iff {X : Type*} [NormedAddCommGroup X] {r p : ℝ}
    {f : (ℕ →₀ ℕ) → X} :
    InBanachHidaDist r p f ↔ Summable fun α : ℕ →₀ ℕ ↦ ‖f α‖ ^ 2 * hidaDualWeight r p α :=
  Iff.rfl

/-- Squared weighted norm `‖f‖²_{X ⊗ (FS)_{-r, -p}}`. -/
noncomputable def banachHidaDistNormSq {X : Type*} [NormedAddCommGroup X] (r p : ℝ)
    (f : (ℕ →₀ ℕ) → X) : ℝ :=
  ∑' α : ℕ →₀ ℕ, ‖f α‖ ^ 2 * hidaDualWeight r p α

theorem banachHidaDistNormSq_def {X : Type*} [NormedAddCommGroup X] :
    banachHidaDistNormSq (X := X) = fun r p f ↦
      ∑' α : ℕ →₀ ℕ, ‖f α‖ ^ 2 * hidaDualWeight r p α := (rfl)

@[simp]
theorem banachHidaDistNormSq_apply {X : Type*} [NormedAddCommGroup X] (r p : ℝ)
    (f : (ℕ →₀ ℕ) → X) :
    banachHidaDistNormSq r p f = ∑' α : ℕ →₀ ℕ, ‖f α‖ ^ 2 * hidaDualWeight r p α := (rfl)

theorem banachHidaDistNormSq_nonneg {X : Type*} [NormedAddCommGroup X] {r p : ℝ}
    (hr : 2 ≤ r) (f : (ℕ →₀ ℕ) → X) : 0 ≤ banachHidaDistNormSq r p f :=
  tsum_nonneg fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr α)

/-- Weighted norm `‖f‖_{X ⊗ (FS)_{-r, -p}} = √(banachHidaDistNormSq r p f)`. -/
noncomputable def banachHidaDistNorm {X : Type*} [NormedAddCommGroup X] (r p : ℝ)
    (f : (ℕ →₀ ℕ) → X) : ℝ :=
  Real.sqrt (banachHidaDistNormSq r p f)

theorem banachHidaDistNorm_def {X : Type*} [NormedAddCommGroup X] :
    banachHidaDistNorm (X := X) = fun r p f ↦ Real.sqrt (banachHidaDistNormSq r p f) := (rfl)

@[simp]
theorem banachHidaDistNorm_apply {X : Type*} [NormedAddCommGroup X] (r p : ℝ)
    (f : (ℕ →₀ ℕ) → X) :
    banachHidaDistNorm r p f = Real.sqrt (banachHidaDistNormSq r p f) := (rfl)

theorem banachHidaDistNorm_nonneg {X : Type*} [NormedAddCommGroup X] (r p : ℝ)
    (f : (ℕ →₀ ℕ) → X) : 0 ≤ banachHidaDistNorm r p f :=
  Real.sqrt_nonneg _

theorem banachHidaDistNorm_sq {X : Type*} [NormedAddCommGroup X] {r p : ℝ}
    (hr : 2 ≤ r) (f : (ℕ →₀ ℕ) → X) :
    (banachHidaDistNorm r p f) ^ 2 = banachHidaDistNormSq r p f :=
  Real.sq_sqrt (banachHidaDistNormSq_nonneg hr f)

theorem InBanachHidaDist.mono_r {X : Type*} [NormedAddCommGroup X] {r₁ r₂ p : ℝ}
    (hr₁ : 2 ≤ r₁) (hr : r₁ ≤ r₂) {f : (ℕ →₀ ℕ) → X} (hf : InBanachHidaDist r₁ p f) :
    InBanachHidaDist r₂ p f :=
  hf.of_nonneg_of_le (fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg (hr₁.trans hr) α))
    fun α ↦ mul_le_mul_of_nonneg_left (hidaDualWeight_anti hr₁ hr le_rfl α) (sq_nonneg _)

theorem InBanachHidaDist.mono_p {X : Type*} [NormedAddCommGroup X] {r p q : ℝ}
    (hr : 2 ≤ r) (hpq : p ≤ q) {f : (ℕ →₀ ℕ) → X} (hf : InBanachHidaDist r p f) :
    InBanachHidaDist r q f :=
  hf.of_nonneg_of_le (fun α ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr α))
    fun α ↦ mul_le_mul_of_nonneg_left (hidaDualWeight_anti hr le_rfl hpq α) (sq_nonneg _)

theorem banachHidaDistNormSq_le_of_le {X : Type*} [NormedAddCommGroup X] {r₁ r₂ p₁ p₂ : ℝ}
    (hr₁ : 2 ≤ r₁) (hr : r₁ ≤ r₂) (hp : p₁ ≤ p₂) {f : (ℕ →₀ ℕ) → X}
    (hf : InBanachHidaDist r₁ p₁ f) :
    banachHidaDistNormSq r₂ p₂ f ≤ banachHidaDistNormSq r₁ p₁ f := by
  have hf₂ : InBanachHidaDist r₂ p₂ f := (hf.mono_r hr₁ hr).mono_p (hr₁.trans hr) hp
  exact hf₂.tsum_le_tsum
    (fun α ↦ mul_le_mul_of_nonneg_left (hidaDualWeight_anti hr₁ hr hp α) (sq_nonneg _)) hf

theorem banachHidaDistNorm_le_of_le {X : Type*} [NormedAddCommGroup X] {r₁ r₂ p₁ p₂ : ℝ}
    (hr₁ : 2 ≤ r₁) (hr : r₁ ≤ r₂) (hp : p₁ ≤ p₂) {f : (ℕ →₀ ℕ) → X}
    (hf : InBanachHidaDist r₁ p₁ f) :
    banachHidaDistNorm r₂ p₂ f ≤ banachHidaDistNorm r₁ p₁ f :=
  Real.sqrt_le_sqrt (banachHidaDistNormSq_le_of_le hr₁ hr hp hf)

theorem inBanachHidaDist_real_iff {r p : ℝ} {b : (ℕ →₀ ℕ) → ℝ} :
    InBanachHidaDist r p b ↔ InHidaDistHilbert r p b := by
  simp only [inBanachHidaDist_iff, inHidaDistHilbert_iff, Real.norm_eq_abs, sq_abs]

theorem banachHidaDistNormSq_real (r p : ℝ) (b : (ℕ →₀ ℕ) → ℝ) :
    banachHidaDistNormSq r p b = hidaDistNormSq r p b := by
  simp only [banachHidaDistNormSq_apply, hidaDistNormSq_apply, Real.norm_eq_abs, sq_abs]

theorem banachHidaDistNorm_real (r p : ℝ) (b : (ℕ →₀ ℕ) → ℝ) :
    banachHidaDistNorm r p b = hidaDistNorm r p b := by
  simp only [banachHidaDistNorm_apply, hidaDistNorm_apply, banachHidaDistNormSq_real]

theorem norm_le_of_inBanachHidaDist {X : Type*} [NormedAddCommGroup X] {r p : ℝ}
    (hr : 2 ≤ r) {f : (ℕ →₀ ℕ) → X} (hf : InBanachHidaDist r p f) (α : ℕ →₀ ℕ) :
    ‖f α‖ ≤ banachHidaDistNorm r p f / Real.sqrt (hidaDualWeight r p α) := by
  have hw_pos : 0 < hidaDualWeight r p α := hidaDualWeight_pos hr α
  have hsqrt_pos : 0 < Real.sqrt (hidaDualWeight r p α) := Real.sqrt_pos.mpr hw_pos
  have hle : ‖f α‖ ^ 2 * hidaDualWeight r p α ≤ banachHidaDistNormSq r p f :=
    hf.le_tsum α fun β _ ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr β)
  rw [le_div_iff₀ hsqrt_pos]
  have hsq : (‖f α‖ * Real.sqrt (hidaDualWeight r p α)) ^ 2 ≤ (banachHidaDistNorm r p f) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hw_pos.le, banachHidaDistNorm_sq hr f]
    exact hle
  nlinarith [norm_nonneg (f α), banachHidaDistNorm_nonneg r p f]

@[simp]
theorem hidaDualWeight_zero (r p : ℝ) : hidaDualWeight r p 0 = 1 := by
  simp [hidaDualWeight_apply, show (1 : ℝ) + 1 = 2 by norm_num]

end BanachHidaDistSpace

/-! ### 2. Closedness under Wick multiplication (Theorem 1.1 & Corollary 1.1) -/

section WickClosure

private lemma card_antidiagonal_le (γ : ℕ →₀ ℕ) :
    (Finset.antidiagonal γ).card ≤ 2 ^ miLen γ := by
  classical
  let s := γ.support
  let T := Fintype.piFinset fun i : s ↦ Finset.range (γ i.1 + 1)
  let Φ : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) → (s → ℕ) := fun p i ↦ p.1 i.1
  have hmem : ∀ p ∈ Finset.antidiagonal γ, Φ p ∈ T := fun p hp ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr <| Nat.lt_succ_of_le <| by
      have := congrArg (fun f : ℕ →₀ ℕ ↦ f i.1) (Finset.mem_antidiagonal.mp hp)
      simp only [Finsupp.coe_add, Pi.add_apply] at this
      dsimp [Φ]
      omega
  have hinj : Set.InjOn Φ (Finset.antidiagonal γ) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    have h1 := Finset.mem_antidiagonal.mp hp₁
    have h2 := Finset.mem_antidiagonal.mp hp₂
    have hfst : p₁.1 = p₂.1 := Finsupp.ext fun j ↦ by
      by_cases hj : j ∈ s
      · exact congrFun heq ⟨j, hj⟩
      · have hj0 : γ j = 0 := Finsupp.notMem_support_iff.mp hj
        have e1 := congrArg (fun f : ℕ →₀ ℕ ↦ f j) h1
        have e2 := congrArg (fun f : ℕ →₀ ℕ ↦ f j) h2
        simp only [Finsupp.coe_add, Pi.add_apply, hj0] at e1 e2
        omega
    exact Prod.ext hfst (add_left_cancel (hfst ▸ h1.trans h2.symm))
  have hT : T.card ≤ 2 ^ miLen γ := by
    rw [Fintype.card_piFinset,
      Finset.prod_coe_sort s fun i ↦ (Finset.range (γ i + 1)).card]
    simp_rw [Finset.card_range]
    rw [miLen_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun i _ ↦ Nat.lt_two_pow_self
  exact (Finset.card_le_card_of_injOn Φ hmem hinj).trans hT

private lemma four_pow_mul_gamma_le {x y : ℝ} (hx : 4 ≤ x) {m : ℕ} (hxy : x + (m : ℝ) ≤ y) :
    (4 : ℝ) ^ m * Real.Gamma (x + 1) ≤ Real.Gamma (y + 1) := by
  have hstep : ∀ k : ℕ, (4 : ℝ) ^ k * Real.Gamma (x + 1) ≤ Real.Gamma (x + (k : ℝ) + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hxm : 4 ≤ x + (k : ℝ) + 1 := by linarith
      calc (4 : ℝ) ^ (k + 1) * Real.Gamma (x + 1)
          = 4 * ((4 : ℝ) ^ k * Real.Gamma (x + 1)) := by rw [pow_succ]; ring
        _ ≤ (x + (k : ℝ) + 1) * Real.Gamma (x + (k : ℝ) + 1) :=
            mul_le_mul hxm ih (mul_nonneg (by positivity)
              (Real.Gamma_pos_of_pos (by positivity)).le) (by positivity)
        _ = Real.Gamma (x + ((k + 1 : ℕ) : ℝ) + 1) := by
            rw [Nat.cast_add, Nat.cast_one,
              show x + ((k : ℝ) + 1) + 1 = (x + k + 1) + 1 by ring]
            exact (Real.Gamma_add_one (s := x + (k : ℝ) + 1) (by positivity)).symm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact (hstep m).trans (gamma_add_one_mono (by linarith) hxy)

private lemma rpow_pred_cube_add_linear_le {r : ℝ} (hr : 2 ≤ r) {N : ℕ} (hN : 2 ≤ N) :
    r ^ ((N - 1) ^ 3 + 1) + (2 * (N : ℝ) + 10) ≤ r ^ (N ^ 3) := by
  have hx4 : 4 ≤ r ^ ((N - 1) ^ 3 + 1) := by
    have h2 : 2 ≤ (N - 1) ^ 3 + 1 := by
      have : 1 ≤ N - 1 := by omega
      have : 1 ≤ (N - 1) ^ 3 := Nat.pow_pos this
      omega
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr 2
      _ ≤ r ^ ((N - 1) ^ 3 + 1) := pow_le_pow_right₀ (by linarith) h2
  have hexp : (N - 1) ^ 3 + 1 + 3 * N * (N - 1) = N ^ 3 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ N)
    rw [Nat.add_sub_cancel]; ring
  have hdiff_exp : 2 * N + 2 ≤ 3 * N * (N - 1) := by
    rcases (by omega : N = 2 ∨ 3 ≤ N) with rfl | hN3
    · norm_num
    · have : 6 ≤ 3 * (N - 1) := by omega
      nlinarith
  have hpow2 : 2 * (N : ℝ) + 11 ≤ (2 : ℝ) ^ (2 * N + 2) := by
    have h2N_nat : ∀ n : ℕ, 2 ≤ n → n + 2 ≤ 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ]; omega
    have h2N : (N : ℝ) + 2 ≤ (2 : ℝ) ^ N := by exact_mod_cast h2N_nat N hN
    calc 2 * (N : ℝ) + 11 ≤ 4 * ((N : ℝ) + 2) ^ 2 - 1 := by
          have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          nlinarith [show (2 : ℝ) ≤ (N : ℝ) from by exact_mod_cast hN]
      _ ≤ 4 * ((2 : ℝ) ^ N) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) h2N 2; linarith
      _ = (2 : ℝ) ^ (2 * N + 2) := by
          rw [pow_add, mul_comm 2 N, pow_mul]; norm_num; ring
  have hgap : 2 * (N : ℝ) + 10 ≤ 4 * (r ^ (3 * N * (N - 1)) - 1) := by
    have hr_pow : (2 : ℝ) ^ (2 * N + 2) ≤ r ^ (3 * N * (N - 1)) :=
      (pow_le_pow_right₀ (by norm_num) hdiff_exp).trans (pow_le_pow_left₀ (by positivity) hr _)
    linarith
  calc r ^ ((N - 1) ^ 3 + 1) + (2 * (N : ℝ) + 10)
      ≤ r ^ ((N - 1) ^ 3 + 1) + r ^ ((N - 1) ^ 3 + 1) * (r ^ (3 * N * (N - 1)) - 1) := by
        have hmul : 4 * (r ^ (3 * N * (N - 1)) - 1) ≤
            r ^ ((N - 1) ^ 3 + 1) * (r ^ (3 * N * (N - 1)) - 1) :=
          mul_le_mul_of_nonneg_right hx4 (sub_nonneg.mpr (one_le_pow₀ (by linarith)))
        linarith
    _ = r ^ ((N - 1) ^ 3 + 1 + 3 * N * (N - 1)) := by rw [pow_add]; ring
    _ = r ^ (N ^ 3) := by rw [hexp]

private lemma hidaDualWeight_interior_le {r s p q : ℝ} (hr : 2 ≤ r) (hrs : r ≤ s)
    (_hpq : p ≤ q) {α β : ℕ →₀ ℕ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    hidaDualWeight s q (α + β) ≤
      (2 : ℝ) ^ (miLen (α + β)) * (4 : ℝ) ^ (-((2 * miLen (α + β) + 10 : ℕ) : ℝ)) *
        hidaDualWeight r p α * hidaDualWeight r p β * (twoN (α + β) : ℝ) ^ (-(q - p)) := by
  have hs : 2 ≤ s := hr.trans hrs
  let N := miLen (α + β)
  have hN2 : 2 ≤ N := by
    have h1 := miLen_pos_iff.mpr hα
    have h2 := miLen_pos_iff.mpr hβ
    dsimp [N]; rw [miLen_add]; omega
  rw [hidaDualWeight_apply, hidaDualWeight_apply, hidaDualWeight_apply]
  have hf : (miFact (α + β) : ℝ) ≤ (miFact α : ℝ) * (miFact β : ℝ) * (2 : ℝ) ^ N := by
    have hN_eq : N = miLen α + miLen β := by dsimp [N]; rw [miLen_add]
    rw [hN_eq]
    exact_mod_cast miFact_add_le α β
  have hΓ_ab : Real.Gamma (r ^ (miLen α ^ 3) + 1) * Real.Gamma (r ^ (miLen β ^ 3) + 1) ≤
      Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) :=
    (gamma_add_one_mul_le (by positivity) (by positivity)).trans
      (gamma_add_one_mono (le_add_of_le_of_nonneg (one_le_pow₀ (by linarith)) (by positivity)) <| by
        have hlen1 : 1 ≤ miLen α := miLen_pos_iff.mpr hα
        have hlen2 : 1 ≤ miLen β := miLen_pos_iff.mpr hβ
        have hcube := nat_cube_sum_le_pred_cube_add_one hlen1 hlen2
        have h1 : 2 ≤ r ^ (miLen α ^ 3) :=
          hr.trans (le_self_pow₀ (by linarith) (Nat.pow_pos hlen1).ne')
        have h2 : 2 ≤ r ^ (miLen β ^ 3) :=
          hr.trans (le_self_pow₀ (by linarith) (Nat.pow_pos hlen2).ne')
        have hprod : r ^ (miLen α ^ 3) + r ^ (miLen β ^ 3) ≤ r ^ (miLen α ^ 3 + miLen β ^ 3) := by
          rw [pow_add]; nlinarith
        exact hprod.trans (pow_le_pow_right₀ (by linarith) (by simpa [N, miLen_add] using hcube)))
  have hΓ_gap : (4 : ℝ) ^ (2 * N + 10) * Real.Gamma (r ^ ((N - 1) ^ 3 + 1) + 1) ≤
      Real.Gamma (s ^ (N ^ 3) + 1) := by
    have hx4 : 4 ≤ r ^ ((N - 1) ^ 3 + 1) := by
      have : 2 ≤ (N - 1) ^ 3 + 1 := by
        have : 1 ≤ (N - 1) ^ 3 := Nat.pow_pos (by omega)
        omega
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr 2
        _ ≤ r ^ ((N - 1) ^ 3 + 1) := pow_le_pow_right₀ (by linarith) this
    have hxy : r ^ ((N - 1) ^ 3 + 1) + ((2 * N + 10 : ℕ) : ℝ) ≤ s ^ (N ^ 3) := by
      have h1 := rpow_pred_cube_add_linear_le hr hN2
      have h2 : r ^ (N ^ 3) ≤ s ^ (N ^ 3) := pow_le_pow_left₀ (by positivity) hrs (N ^ 3)
      push_cast; linarith
    exact four_pow_mul_gamma_le hx4 hxy
  have hΓ_r1 : 0 < Real.Gamma (r ^ (miLen α ^ 3) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ_r2 : 0 < Real.Gamma (r ^ (miLen β ^ 3) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ_prod : (4 : ℝ) ^ (2 * N + 10) *
      (Real.Gamma (r ^ (miLen α ^ 3) + 1) * Real.Gamma (r ^ (miLen β ^ 3) + 1)) ≤
      Real.Gamma (s ^ (miLen (α + β) ^ 3) + 1) :=
    (mul_le_mul_of_nonneg_left hΓ_ab (by positivity)).trans hΓ_gap
  have hΓ_inv : (Real.Gamma (s ^ (miLen (α + β) ^ 3) + 1))⁻¹ ≤
      (4 : ℝ) ^ (-((2 * N + 10 : ℕ) : ℝ)) *
        (Real.Gamma (r ^ (miLen α ^ 3) + 1))⁻¹ * (Real.Gamma (r ^ (miLen β ^ 3) + 1))⁻¹ := by
    have hinv := inv_anti₀ (mul_pos (by positivity) (mul_pos hΓ_r1 hΓ_r2)) hΓ_prod
    refine hinv.trans_eq ?_
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_inv, mul_inv]; ring
  have htwoN : (twoN (α + β) : ℝ) ^ (-q) =
      (twoN α : ℝ) ^ (-p) * (twoN β : ℝ) ^ (-p) * (twoN (α + β) : ℝ) ^ (-(q - p)) := by
    rw [← twoN_rpow_add, ← twoN_rpow_add_exp]; congr 1; ring
  calc (miFact (α + β) : ℝ) * (Real.Gamma (s ^ (miLen (α + β) ^ 3) + 1))⁻¹ *
        (twoN (α + β) : ℝ) ^ (-q)
      ≤ ((miFact α : ℝ) * (miFact β : ℝ) * (2 : ℝ) ^ N) *
          ((4 : ℝ) ^ (-((2 * N + 10 : ℕ) : ℝ)) *
            (Real.Gamma (r ^ (miLen α ^ 3) + 1))⁻¹ * (Real.Gamma (r ^ (miLen β ^ 3) + 1))⁻¹) *
          (twoN (α + β) : ℝ) ^ (-q) :=
        mul_le_mul (mul_le_mul hf hΓ_inv (inv_nonneg.mpr (Real.Gamma_pos_of_pos (by positivity)).le)
          (by positivity)) le_rfl (twoN_rpow_pos _ _).le (by positivity)
    _ = (2 : ℝ) ^ N * (4 : ℝ) ^ (-((2 * N + 10 : ℕ) : ℝ)) *
          ((miFact α : ℝ) * (Real.Gamma (r ^ (miLen α ^ 3) + 1))⁻¹ * (twoN α : ℝ) ^ (-p)) *
          ((miFact β : ℝ) * (Real.Gamma (r ^ (miLen β ^ 3) + 1))⁻¹ * (twoN β : ℝ) ^ (-p)) *
          (twoN (α + β) : ℝ) ^ (-(q - p)) := by rw [htwoN]; ring

private noncomputable def wickRem {X : Type*} [NormedRing X] (f g : (ℕ →₀ ℕ) → X)
    (γ : ℕ →₀ ℕ) : X :=
  ∑ p ∈ (Finset.antidiagonal γ).filter (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0), f p.1 * g p.2

private lemma wickConv_eq_split {X : Type*} [NormedRing X] (f g : (ℕ →₀ ℕ) → X)
    {γ : ℕ →₀ ℕ} (hγ : γ ≠ 0) :
    wickConv f g γ = (f 0 * g γ + f γ * g 0) + wickRem f g γ := by
  classical
  rw [wickConv_apply, wickRem]
  have hdisj : Disjoint {(0, γ), (γ, 0)}
      ((Finset.antidiagonal γ).filter fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0) :=
    Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁
      simp only [Finset.mem_filter] at hp₂
      rcases hp₁ with rfl | rfl <;> exact absurd rfl (by tauto)
  have hunion : {(0, γ), (γ, 0)} ∪
      ((Finset.antidiagonal γ).filter fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0) = Finset.antidiagonal γ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_antidiagonal]
    constructor
    · rintro ((rfl | rfl) | ⟨h, _⟩)
      · exact zero_add γ
      · exact add_zero γ
      · exact h
    · intro h
      by_cases h1 : p.1 = 0
      · left; left; exact Prod.ext h1 (by simpa [h1] using h)
      · by_cases h2 : p.2 = 0
        · left; right; exact Prod.ext (by simpa [h2] using h) h2
        · exact Or.inr ⟨h, h1, h2⟩
  have hne : (0, γ) ≠ (γ, 0) := fun h ↦ hγ (congrArg Prod.fst h).symm
  conv_lhs => rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair hne]

private lemma wickRem_eq_zero_of_miLen_le_one {X : Type*} [NormedRing X] (f g : (ℕ →₀ ℕ) → X)
    {γ : ℕ →₀ ℕ} (hγ : miLen γ ≤ 1) : wickRem f g γ = 0 := by
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
  have h1 := miLen_pos_iff.mpr hp.2.1
  have h2 := miLen_pos_iff.mpr hp.2.2
  have hsum := congrArg miLen hp.1
  rw [miLen_add] at hsum
  omega

private lemma wickRem_term_le {X : Type*} [NormedRing X] {r s p q : ℝ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (hpq : p ≤ q) (f g : (ℕ →₀ ℕ) → X) (γ : ℕ →₀ ℕ) :
    ‖wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ ≤
      (4 : ℝ) ^ (-12 : ℝ) * (twoN γ : ℝ) ^ (-(q - p)) *
        ∑ ab ∈ (Finset.antidiagonal γ).filter (fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0),
          (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) * (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2) := by
  have hs : 2 ≤ s := hr.trans hrs
  rcases le_or_gt (miLen γ) 1 with hle | hge
  · rw [wickRem_eq_zero_of_miLen_le_one f g hle, norm_zero, zero_pow two_ne_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (by positivity) (twoN_rpow_pos γ _).le)
      (Finset.sum_nonneg fun ab _ ↦ mul_nonneg
        (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.1))
        (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.2)))
  · let S := (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)
    have hnorm : ‖wickRem f g γ‖ ≤ ∑ ab ∈ S, ‖f ab.1‖ * ‖g ab.2‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun ab _ ↦ norm_mul_le _ _)
    have hsq1 : ‖wickRem f g γ‖ ^ 2 ≤ (∑ ab ∈ S, ‖f ab.1‖ * ‖g ab.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs : (∑ ab ∈ S, (1 : ℝ) * (‖f ab.1‖ * ‖g ab.2‖)) ^ 2 ≤
        (S.card : ℝ) * ∑ ab ∈ S, ‖f ab.1‖ ^ 2 * ‖g ab.2‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun ab ↦ ‖f ab.1‖ * ‖g ab.2‖)
      simpa [mul_pow] using h
    have hcard : (S.card : ℝ) ≤ (2 : ℝ) ^ miLen γ := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (card_antidiagonal_le γ)
    have hsq : ‖wickRem f g γ‖ ^ 2 ≤
        (2 : ℝ) ^ miLen γ * ∑ ab ∈ S, ‖f ab.1‖ ^ 2 * ‖g ab.2‖ ^ 2 := by
      simp only [one_mul] at hcs
      exact hsq1.trans (hcs.trans (mul_le_mul_of_nonneg_right hcard
        (Finset.sum_nonneg fun _ _ ↦ by positivity)))
    calc ‖wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ
        ≤ ((2 : ℝ) ^ miLen γ * ∑ ab ∈ S, ‖f ab.1‖ ^ 2 * ‖g ab.2‖ ^ 2) *
            hidaDualWeight s q γ :=
          mul_le_mul_of_nonneg_right hsq (hidaDualWeight_nonneg hs γ)
      _ = ∑ ab ∈ S, (2 : ℝ) ^ miLen γ * (‖f ab.1‖ ^ 2 * ‖g ab.2‖ ^ 2 * hidaDualWeight s q γ) := by
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      _ ≤ ∑ ab ∈ S, (4 : ℝ) ^ (-12 : ℝ) * (twoN γ : ℝ) ^ (-(q - p)) *
            ((‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
              (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2)) := by
          refine Finset.sum_le_sum fun ab hab ↦ ?_
          rw [Finset.mem_filter, Finset.mem_antidiagonal] at hab
          have hw := hab.1 ▸ hidaDualWeight_interior_le hr hrs hpq hab.2.1 hab.2.2
          have hw' : (2 : ℝ) ^ miLen γ * hidaDualWeight s q γ ≤
              (4 : ℝ) ^ (-12 : ℝ) * (twoN γ : ℝ) ^ (-(q - p)) *
                (hidaDualWeight r p ab.1 * hidaDualWeight r p ab.2) := by
            have hcoef : (2 : ℝ) ^ miLen γ *
                ((2 : ℝ) ^ miLen γ * (4 : ℝ) ^ (-((2 * miLen γ + 10 : ℕ) : ℝ))) ≤
                (4 : ℝ) ^ (-12 : ℝ) := by
              have h42 : (2 : ℝ) ^ miLen γ * (2 : ℝ) ^ miLen γ = (4 : ℝ) ^ (miLen γ : ℝ) := by
                rw [Real.rpow_natCast, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul,
                  ← pow_add, two_mul]
              rw [← mul_assoc, h42, ← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hN : (2 : ℝ) ≤ (miLen γ : ℝ) := by exact_mod_cast hge
              push_cast; linarith
            calc (2 : ℝ) ^ miLen γ * hidaDualWeight s q γ
                ≤ (2 : ℝ) ^ miLen γ *
                    ((2 : ℝ) ^ miLen (ab.1 + ab.2) *
                      (4 : ℝ) ^ (-((2 * miLen (ab.1 + ab.2) + 10 : ℕ) : ℝ)) *
                      hidaDualWeight r p ab.1 * hidaDualWeight r p ab.2 *
                      (twoN (ab.1 + ab.2) : ℝ) ^ (-(q - p))) := by
                  rw [hab.1]
                  exact mul_le_mul_of_nonneg_left hw (by positivity)
              _ = ((2 : ℝ) ^ miLen γ *
                    ((2 : ℝ) ^ miLen γ * (4 : ℝ) ^ (-((2 * miLen γ + 10 : ℕ) : ℝ)))) *
                    (twoN γ : ℝ) ^ (-(q - p)) *
                    (hidaDualWeight r p ab.1 * hidaDualWeight r p ab.2) := by
                  rw [hab.1]; ring
              _ ≤ (4 : ℝ) ^ (-12 : ℝ) * (twoN γ : ℝ) ^ (-(q - p)) *
                    (hidaDualWeight r p ab.1 * hidaDualWeight r p ab.2) := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hcoef (twoN_rpow_pos γ _).le)
                    (mul_nonneg (hidaDualWeight_nonneg hr ab.1) (hidaDualWeight_nonneg hr ab.2))
          calc (2 : ℝ) ^ miLen γ * (‖f ab.1‖ ^ 2 * ‖g ab.2‖ ^ 2 * hidaDualWeight s q γ)
              = (‖f ab.1‖ ^ 2 * ‖g ab.2‖ ^ 2) * ((2 : ℝ) ^ miLen γ * hidaDualWeight s q γ) := by
                ring
            _ ≤ (‖f ab.1‖ ^ 2 * ‖g ab.2‖ ^ 2) *
                  ((4 : ℝ) ^ (-12 : ℝ) * (twoN γ : ℝ) ^ (-(q - p)) *
                    (hidaDualWeight r p ab.1 * hidaDualWeight r p ab.2)) :=
                mul_le_mul_of_nonneg_left hw' (by positivity)
            _ = _ := by ring
      _ = (4 : ℝ) ^ (-12 : ℝ) * (twoN γ : ℝ) ^ (-(q - p)) *
            ∑ ab ∈ S, (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
              (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2) := by
          rw [Finset.mul_sum]

private lemma linear_term_le {X : Type*} [NormedRing X] {r s p q : ℝ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (_hpq : p ≤ q) (f g : (ℕ →₀ ℕ) → X) (γ : ℕ →₀ ℕ) :
    ‖f 0 * g γ + f γ * g 0‖ ^ 2 * hidaDualWeight s q γ ≤
      2 * (twoN γ : ℝ) ^ (-(q - p)) *
        (‖f 0‖ ^ 2 * (‖g γ‖ ^ 2 * hidaDualWeight r p γ) +
          ‖g 0‖ ^ 2 * (‖f γ‖ ^ 2 * hidaDualWeight r p γ)) := by
  have hs : 2 ≤ s := hr.trans hrs
  have h1 : ‖f 0 * g γ + f γ * g 0‖ ≤ ‖f 0‖ * ‖g γ‖ + ‖f γ‖ * ‖g 0‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  have h2 : ‖f 0 * g γ + f γ * g 0‖ ^ 2 ≤
      2 * (‖f 0‖ ^ 2 * ‖g γ‖ ^ 2 + ‖g 0‖ ^ 2 * ‖f γ‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖f 0‖ * ‖g γ‖ - ‖f γ‖ * ‖g 0‖)]
  have hw : hidaDualWeight s q γ ≤ (twoN γ : ℝ) ^ (-(q - p)) * hidaDualWeight r p γ := by
    refine (hidaDualWeight_anti hr hrs le_rfl γ).trans_eq ?_
    rw [hidaDualWeight_apply, hidaDualWeight_apply,
      show -q = -(q - p) + -p by ring, twoN_rpow_add_exp]; ring
  calc ‖f 0 * g γ + f γ * g 0‖ ^ 2 * hidaDualWeight s q γ
      ≤ (2 * (‖f 0‖ ^ 2 * ‖g γ‖ ^ 2 + ‖g 0‖ ^ 2 * ‖f γ‖ ^ 2)) *
          ((twoN γ : ℝ) ^ (-(q - p)) * hidaDualWeight r p γ) :=
        mul_le_mul h2 hw (hidaDualWeight_nonneg hs γ) (by positivity)
    _ = _ := by ring

private lemma summable_wickRem_tail {X : Type*} [NormedRing X] {r p : ℝ} (hr : 2 ≤ r)
    {f g : (ℕ →₀ ℕ) → X} (hf : InBanachHidaDist r p f) (hg : InBanachHidaDist r p g) :
    Summable (fun γ : ℕ →₀ ℕ ↦
        ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
          (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
            (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2)) ∧
      (∑' γ : ℕ →₀ ℕ,
        ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
          (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
            (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2)) ≤
        (∑' α : ℕ →₀ ℕ, if α = 0 then 0 else ‖f α‖ ^ 2 * hidaDualWeight r p α) *
          (∑' β : ℕ →₀ ℕ, if β = 0 then 0 else ‖g β‖ ^ 2 * hidaDualWeight r p β) := by
  let F : (ℕ →₀ ℕ) → ℝ := fun α ↦ if α = 0 then 0 else ‖f α‖ ^ 2 * hidaDualWeight r p α
  let G : (ℕ →₀ ℕ) → ℝ := fun β ↦ if β = 0 then 0 else ‖g β‖ ^ 2 * hidaDualWeight r p β
  have hF_nn : ∀ α, 0 ≤ F α := fun α ↦ by
    dsimp [F]
    split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr α)]
  have hG_nn : ∀ β, 0 ≤ G β := fun β ↦ by
    dsimp [G]
    split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr β)]
  have hF_sum : Summable F := (inBanachHidaDist_iff.mp hf).of_nonneg_of_le hF_nn fun α ↦ by
    dsimp [F]; split_ifs; exacts [mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr α), le_rfl]
  have hG_sum : Summable G := (inBanachHidaDist_iff.mp hg).of_nonneg_of_le hG_nn fun β ↦ by
    dsimp [G]; split_ifs; exacts [mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr β), le_rfl]
  have h_fin : ∀ s : Finset (ℕ →₀ ℕ),
      ∑ γ ∈ s, ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
        (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) * (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2) ≤
      (∑' α, F α) * (∑' β, G β) := by
    intro s
    classical
    let K := s.biUnion fun γ ↦ (Finset.antidiagonal γ).image Prod.fst
    let L := s.biUnion fun γ ↦ (Finset.antidiagonal γ).image Prod.snd
    rw [Finset.sum_sigma']
    have hmap : ∀ x ∈ s.sigma (fun γ ↦ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)),
        x.2 ∈ K ×ˢ L := fun x hx ↦ by
      rw [Finset.mem_sigma, Finset.mem_filter] at hx
      exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨x.1, hx.1,
        Finset.mem_image_of_mem _ hx.2.1⟩,
        Finset.mem_biUnion.mpr ⟨x.1, hx.1, Finset.mem_image_of_mem _ hx.2.1⟩⟩
    have hinj : Set.InjOn (fun x : Σ _ : ℕ →₀ ℕ, (ℕ →₀ ℕ) × (ℕ →₀ ℕ) ↦ x.2)
        (s.sigma fun γ ↦ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)) := by
      rintro ⟨γ₁, ab₁⟩ h₁ ⟨γ₂, ab₂⟩ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter,
        Finset.mem_antidiagonal] at h₁ h₂
      have hγ : γ₁ = γ₂ := by dsimp only at heq; rw [← h₁.2.1, ← h₂.2.1, heq]
      subst hγ; congr 1
    have hsum_eq : ∑ x ∈ s.sigma (fun γ ↦
          (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)),
          (‖f x.2.1‖ ^ 2 * hidaDualWeight r p x.2.1) *
            (‖g x.2.2‖ ^ 2 * hidaDualWeight r p x.2.2) =
        ∑ x ∈ s.sigma (fun γ ↦ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0)),
          F x.2.1 * G x.2.2 := by
      refine Finset.sum_congr rfl fun ⟨γ, ab⟩ hab ↦ ?_
      rw [Finset.mem_sigma, Finset.mem_filter] at hab
      simp [F, G, hab.2.2.1, hab.2.2.2]
    rw [hsum_eq]
    refine (Finset.sum_le_sum_of_injOn (fun x : Σ _ : ℕ →₀ ℕ, (ℕ →₀ ℕ) × (ℕ →₀ ℕ) ↦ x.2) hinj
      (Finset.image_subset_iff.mpr hmap) (fun _ _ ↦ le_rfl)
      (fun _ _ _ ↦ mul_nonneg (hF_nn _) (hG_nn _))).trans ?_
    rw [Finset.sum_product' K L (fun a b ↦ F a * G b), ← Finset.sum_mul_sum]
    exact mul_le_mul (hF_sum.sum_le_tsum K fun _ _ ↦ hF_nn _)
      (hG_sum.sum_le_tsum L fun _ _ ↦ hG_nn _) (Finset.sum_nonneg fun _ _ ↦ hG_nn _)
      (tsum_nonneg hF_nn)
  have hsum : Summable (fun γ : ℕ →₀ ℕ ↦
      ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
        (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) * (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2)) :=
    summable_of_sum_le (fun γ ↦ Finset.sum_nonneg fun ab _ ↦ mul_nonneg
      (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.1))
      (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.2))) h_fin
  exact ⟨hsum, hsum.tsum_le_of_sum_le h_fin⟩

/-- **Theorem 1.1 (Closedness under Wick multiplication, `p ≤ q`)**: if
`f, g ∈ X ⊗ (FS)_{-r, -p}` with `2 ≤ r`, then `f ◇ g ∈ X ⊗ (FS)_{-s, -q}` for every `s ≥ r` and
`q ≥ p`. -/
theorem wickConv_inBanachHidaDist_of_le {X : Type*} [NormedRing X] {r s p q : ℝ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (hpq : p ≤ q)
    {f g : (ℕ →₀ ℕ) → X} (hf : InBanachHidaDist r p f) (hg : InBanachHidaDist r p g) :
    InBanachHidaDist s q (wickConv f g) := by
  have hs : 2 ≤ s := hr.trans hrs
  obtain ⟨hrem_sum, _⟩ := summable_wickRem_tail hr hf hg
  let c₀ : ℝ := ‖f 0‖ ^ 2 * ‖g 0‖ ^ 2
  have h0_sum : Summable (fun γ : ℕ →₀ ℕ ↦ if γ = 0 then c₀ else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun γ hγ ↦ by simp [Finset.mem_singleton.not.mp hγ]
  have hdom : Summable (fun γ : ℕ →₀ ℕ ↦
      (if γ = 0 then c₀ else 0) +
        4 * (‖f 0‖ ^ 2 * (‖g γ‖ ^ 2 * hidaDualWeight r p γ) +
          ‖g 0‖ ^ 2 * (‖f γ‖ ^ 2 * hidaDualWeight r p γ)) +
        2 * (4 : ℝ) ^ (-12 : ℝ) *
          ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
            (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
              (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2)) :=
    (h0_sum.add ((((inBanachHidaDist_iff.mp hg).mul_left (‖f 0‖ ^ 2)).add
      ((inBanachHidaDist_iff.mp hf).mul_left (‖g 0‖ ^ 2))).mul_left 4)).add
      (hrem_sum.mul_left (2 * (4 : ℝ) ^ (-12 : ℝ)))
  refine inBanachHidaDist_iff.mpr <| hdom.of_nonneg_of_le
    (fun γ ↦ mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hs γ)) fun γ ↦ ?_
  by_cases hγ : γ = 0
  · subst hγ
    have hwc : wickConv f g 0 = f 0 * g 0 := by simp [wickConv_apply]
    rw [hwc, hidaDualWeight_zero, mul_one]
    simp only [↓reduceIte]
    have hnn1 : 0 ≤ 4 * (‖f 0‖ ^ 2 * (‖g 0‖ ^ 2 * hidaDualWeight r p 0) +
        ‖g 0‖ ^ 2 * (‖f 0‖ ^ 2 * hidaDualWeight r p 0)) :=
      mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr 0)))
        (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr 0))))
    have hnn2 : 0 ≤ 2 * (4 : ℝ) ^ (-12 : ℝ) *
        ∑ ab ∈ (Finset.antidiagonal (0 : ℕ →₀ ℕ)).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
          (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
            (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun ab _ ↦ mul_nonneg
        (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.1))
        (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.2)))
    have hmul : ‖f 0 * g 0‖ ^ 2 ≤ c₀ :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) 2).trans_eq (by dsimp [c₀]; rw [mul_pow])
    linarith
  · rw [wickConv_eq_split f g hγ]
    have hsplit_sq : ‖f 0 * g γ + f γ * g 0 + wickRem f g γ‖ ^ 2 ≤
        2 * ‖f 0 * g γ + f γ * g 0‖ ^ 2 + 2 * ‖wickRem f g γ‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (f 0 * g γ + f γ * g 0) (wickRem f g γ)) 2
      nlinarith [sq_nonneg (‖f 0 * g γ + f γ * g 0‖ - ‖wickRem f g γ‖)]
    have hlin := linear_term_le hr hrs hpq f g γ
    have hrem := wickRem_term_le hr hrs hpq f g γ
    have hNle1 : (twoN γ : ℝ) ^ (-(q - p)) ≤ 1 := twoN_rpow_le_one (by linarith)
    have hlin2 : 2 * ‖f 0 * g γ + f γ * g 0‖ ^ 2 * hidaDualWeight s q γ ≤
        4 * (‖f 0‖ ^ 2 * (‖g γ‖ ^ 2 * hidaDualWeight r p γ) +
          ‖g 0‖ ^ 2 * (‖f γ‖ ^ 2 * hidaDualWeight r p γ)) := by
      have hnn : 0 ≤ ‖f 0‖ ^ 2 * (‖g γ‖ ^ 2 * hidaDualWeight r p γ) +
          ‖g 0‖ ^ 2 * (‖f γ‖ ^ 2 * hidaDualWeight r p γ) := add_nonneg
        (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr γ)))
        (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr γ)))
      calc 2 * ‖f 0 * g γ + f γ * g 0‖ ^ 2 * hidaDualWeight s q γ
          = 2 * (‖f 0 * g γ + f γ * g 0‖ ^ 2 * hidaDualWeight s q γ) := by ring
        _ ≤ 2 * (2 * (twoN γ : ℝ) ^ (-(q - p)) *
              (‖f 0‖ ^ 2 * (‖g γ‖ ^ 2 * hidaDualWeight r p γ) +
                ‖g 0‖ ^ 2 * (‖f γ‖ ^ 2 * hidaDualWeight r p γ))) :=
            mul_le_mul_of_nonneg_left hlin (by norm_num)
        _ ≤ 2 * (2 * 1 * (‖f 0‖ ^ 2 * (‖g γ‖ ^ 2 * hidaDualWeight r p γ) +
              ‖g 0‖ ^ 2 * (‖f γ‖ ^ 2 * hidaDualWeight r p γ))) := by gcongr
        _ = _ := by ring
    have hrem2 : 2 * ‖wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ ≤
        2 * (4 : ℝ) ^ (-12 : ℝ) *
          ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
            (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
              (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2) := by
      have hsum_nn : 0 ≤ ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
          (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
            (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2) :=
        Finset.sum_nonneg fun ab _ ↦ mul_nonneg
          (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.1))
          (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.2))
      calc 2 * ‖wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ
          = 2 * (‖wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ) := by ring
        _ ≤ 2 * ((4 : ℝ) ^ (-12 : ℝ) * (twoN γ : ℝ) ^ (-(q - p)) *
              ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
                (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                  (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2)) :=
            mul_le_mul_of_nonneg_left hrem (by norm_num)
        _ ≤ 2 * ((4 : ℝ) ^ (-12 : ℝ) * 1 *
              ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
                (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                  (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2)) := by gcongr
        _ = _ := by ring
    simp only [hγ, ↓reduceIte, zero_add]
    calc ‖f 0 * g γ + f γ * g 0 + wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ
        ≤ (2 * ‖f 0 * g γ + f γ * g 0‖ ^ 2 + 2 * ‖wickRem f g γ‖ ^ 2) * hidaDualWeight s q γ :=
          mul_le_mul_of_nonneg_right hsplit_sq (hidaDualWeight_nonneg hs γ)
      _ = 2 * ‖f 0 * g γ + f γ * g 0‖ ^ 2 * hidaDualWeight s q γ +
            2 * ‖wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ := by ring
      _ ≤ _ := add_le_add hlin2 hrem2

/-- **Theorem 1.1 (Closedness under Wick multiplication, `q > p`)**: if
`f, g ∈ X ⊗ (FS)_{-r, -p}` with `2 ≤ r`, then `f ◇ g ∈ X ⊗ (FS)_{-s, -q}` for every `s ≥ r` and
`q > p`. -/
theorem wickConv_inBanachHidaDist_of_lt {X : Type*} [NormedRing X] {r s p q : ℝ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (hpq : p < q)
    {f g : (ℕ →₀ ℕ) → X} (hf : InBanachHidaDist r p f) (hg : InBanachHidaDist r p g) :
    InBanachHidaDist s q (wickConv f g) :=
  wickConv_inBanachHidaDist_of_le hr hrs hpq.le hf hg

/-- **Theorem 1.1 (Closedness under Wick multiplication, `q ≥ p - 1 + k`)**: if
`f, g ∈ X ⊗ (FS)_{-r, -p}` with `2 ≤ r`, then `f ◇ g ∈ X ⊗ (FS)_{-s, -q}` whenever `r ≤ s`,
`1 < k`, and `p - 1 + k ≤ q`. -/
theorem wickConv_inBanachHidaDist {X : Type*} [NormedRing X] {r s p k q : ℝ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (hk : 1 < k) (hq : p - 1 + k ≤ q)
    {f g : (ℕ →₀ ℕ) → X} (hf : InBanachHidaDist r p f) (hg : InBanachHidaDist r p g) :
    InBanachHidaDist s q (wickConv f g) :=
  wickConv_inBanachHidaDist_of_le hr hrs (by linarith) hf hg

private lemma norm_add_sq_weighted {a b δ : ℝ} (hδ : 0 < δ) :
    (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have h : 0 ≤ (δ * a - b) ^ 2 := sq_nonneg _
  have h' : 0 ≤ (δ * a - b) ^ 2 / δ := div_nonneg h hδ.le
  have hid : (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 - (a + b) ^ 2 = (δ * a - b) ^ 2 / δ := by
    field_simp [hδ.ne']; ring
  linarith

private lemma tsum_split_zero {f : (ℕ →₀ ℕ) → ℝ} (hf : Summable f) :
    f 0 + ∑' α : ℕ →₀ ℕ, (if α = 0 then 0 else f α) = ∑' α : ℕ →₀ ℕ, f α := by
  have h1 : Summable (fun α : ℕ →₀ ℕ ↦ if α = 0 then f 0 else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun α hα ↦ by simp [Finset.mem_singleton.not.mp hα]
  have heq : (fun α : ℕ →₀ ℕ ↦ (if α = 0 then f 0 else 0) + (if α = 0 then 0 else f α)) = f := by
    ext α; by_cases hα : α = 0 <;> simp [hα]
  have h2 : Summable (fun α : ℕ →₀ ℕ ↦ if α = 0 then 0 else f α) :=
    (heq ▸ hf).sub h1 |>.congr fun α ↦ by by_cases hα : α = 0 <;> simp [hα]
  rw [← tsum_ite_eq (0 : ℕ →₀ ℕ) (fun _ ↦ f 0), ← h1.tsum_add h2, heq]

private lemma one_add_two_rpow_neg_le_tsum_twoN {k : ℝ} (hk : 1 < k) :
    1 + (2 : ℝ) ^ (-k) ≤ ∑' γ : ℕ →₀ ℕ, (twoN γ : ℝ) ^ (-k) := by
  have h0ne : (0 : ℕ →₀ ℕ) ≠ miUnit 0 := (miUnit_ne_zero 0).symm
  have hsum := (summable_twoN_rpow_neg hk).sum_le_tsum {(0 : ℕ →₀ ℕ), miUnit 0}
    fun γ _ ↦ (twoN_rpow_pos γ (-k)).le
  rw [Finset.sum_pair h0ne, twoN_zero, Nat.cast_one, Real.one_rpow, twoN_miUnit] at hsum
  simpa [Nat.cast_ofNat] using hsum

private lemma le_tsum_twoN_of_le_two {k : ℝ} (hk1 : 1 < k) (hk2 : k ≤ 2) :
    (101 / 72 : ℝ) ≤ ∑' γ : ℕ →₀ ℕ, (twoN γ : ℝ) ^ (-k) := by
  let S : Finset (ℕ →₀ ℕ) := {0, miUnit 0, miUnit 1, 2 • miUnit 0, miUnit 2}
  have h01 : (0 : ℕ →₀ ℕ) ≠ miUnit 0 := (miUnit_ne_zero 0).symm
  have h02 : (0 : ℕ →₀ ℕ) ≠ miUnit 1 := (miUnit_ne_zero 1).symm
  have h03 : (0 : ℕ →₀ ℕ) ≠ 2 • miUnit 0 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp [miUnit_apply] at this
  have h04 : (0 : ℕ →₀ ℕ) ≠ miUnit 2 := (miUnit_ne_zero 2).symm
  have h12 : miUnit 0 ≠ miUnit 1 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp [miUnit_apply] at this
  have h13 : miUnit 0 ≠ 2 • miUnit 0 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp [miUnit_apply] at this
  have h14 : miUnit 0 ≠ miUnit 2 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp [miUnit_apply] at this
  have h23 : miUnit 1 ≠ 2 • miUnit 0 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h; simp [miUnit_apply] at this
  have h24 : miUnit 1 ≠ miUnit 2 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h; simp [miUnit_apply] at this
  have h34 : 2 • miUnit 0 ≠ miUnit 2 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h; simp [miUnit_apply] at this
  have hsum := (summable_twoN_rpow_neg hk1).sum_le_tsum S fun γ _ ↦ (twoN_rpow_pos γ (-k)).le
  have hS_eq : ∑ γ ∈ S, (twoN γ : ℝ) ^ (-k) =
      1 + (2 : ℝ) ^ (-k) + (4 : ℝ) ^ (-k) + (4 : ℝ) ^ (-k) + (6 : ℝ) ^ (-k) := by
    dsimp [S]
    rw [Finset.sum_insert (by simp [h01, h02, h03, h04]),
      Finset.sum_insert (by simp [h12, h13, h14]),
      Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_pair h34]
    simp only [twoN_zero, twoN_miUnit, twoN_nsmul, Nat.cast_one, Real.one_rpow, Nat.cast_pow,
      Nat.cast_mul, Nat.cast_ofNat]
    norm_num; ring
  have h2 : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-k) := by
    calc (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (-k) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h4 : (1 / 16 : ℝ) ≤ (4 : ℝ) ^ (-k) := by
    calc (1 / 16 : ℝ) = (4 : ℝ) ^ (-2 : ℝ) := by norm_num
      _ ≤ (4 : ℝ) ^ (-k) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h6 : (1 / 36 : ℝ) ≤ (6 : ℝ) ^ (-k) := by
    calc (1 / 36 : ℝ) = (6 : ℝ) ^ (-2 : ℝ) := by norm_num
      _ ≤ (6 : ℝ) ^ (-k) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith [hsum, hS_eq, h2, h4, h6]

/-- **Theorem 1.1 (Norm estimate for Wick multiplication)**:
`‖f ◇ g‖²_{X ⊗ (FS)_{-s, -q}} ≤
  (∑' γ, (2ℕ)^{-kγ}) * ‖f‖²_{X ⊗ (FS)_{-r, -p}} * ‖g‖²_{X ⊗ (FS)_{-r, -p}}`
for all `2 ≤ r ≤ s`, `k > 1`, and `q ≥ p - 1 + k`. -/
theorem banachHidaDistNormSq_wickConv_le {X : Type*} [NormedRing X] {r s p k q : ℝ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (hk : 1 < k) (hq : p - 1 + k ≤ q)
    {f g : (ℕ →₀ ℕ) → X} (hf : InBanachHidaDist r p f) (hg : InBanachHidaDist r p g) :
    banachHidaDistNormSq s q (wickConv f g) ≤
      (∑' γ : ℕ →₀ ℕ, (twoN γ : ℝ) ^ (-k)) *
        banachHidaDistNormSq r p f * banachHidaDistNormSq r p g := by
  have hs : 2 ≤ s := hr.trans hrs
  have hpq : p ≤ q := by linarith
  have hwsum : InBanachHidaDist s q (wickConv f g) := wickConv_inBanachHidaDist hr hrs hk hq hf hg
  have hwf : Summable fun α : ℕ →₀ ℕ ↦ ‖f α‖ ^ 2 * hidaDualWeight r p α :=
    inBanachHidaDist_iff.mp hf
  have hwg : Summable fun β : ℕ →₀ ℕ ↦ ‖g β‖ ^ 2 * hidaDualWeight r p β :=
    inBanachHidaDist_iff.mp hg
  have hwc_sum : Summable fun γ : ℕ →₀ ℕ ↦ ‖wickConv f g γ‖ ^ 2 * hidaDualWeight s q γ :=
    inBanachHidaDist_iff.mp hwsum
  let A : ℝ := ‖f 0‖
  let B : ℝ := ‖g 0‖
  let fx : (ℕ →₀ ℕ) → ℝ := fun α ↦ if α = 0 then 0 else ‖f α‖ ^ 2 * hidaDualWeight r p α
  let gy : (ℕ →₀ ℕ) → ℝ := fun β ↦ if β = 0 then 0 else ‖g β‖ ^ 2 * hidaDualWeight r p β
  let X' : ℝ := ∑' α : ℕ →₀ ℕ, fx α
  let Y' : ℝ := ∑' β : ℕ →₀ ℕ, gy β
  have hfx_nn : ∀ α, 0 ≤ fx α := fun α ↦ by
    dsimp [fx]
    split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr α)]
  have hgy_nn : ∀ β, 0 ≤ gy β := fun β ↦ by
    dsimp [gy]
    split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr β)]
  have hfx_sum : Summable fx := hwf.of_nonneg_of_le hfx_nn fun α ↦ by
    dsimp [fx]; split_ifs; exacts [mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr α), le_rfl]
  have hgy_sum : Summable gy := hwg.of_nonneg_of_le hgy_nn fun β ↦ by
    dsimp [gy]; split_ifs; exacts [mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr β), le_rfl]
  have hnorm_f : banachHidaDistNormSq r p f = A ^ 2 + X' := by
    rw [banachHidaDistNormSq_apply, ← tsum_split_zero hwf, hidaDualWeight_zero, mul_one]
  have hnorm_g : banachHidaDistNormSq r p g = B ^ 2 + Y' := by
    rw [banachHidaDistNormSq_apply, ← tsum_split_zero hwg, hidaDualWeight_zero, mul_one]
  have hX'_nn : 0 ≤ X' := tsum_nonneg hfx_nn
  have hY'_nn : 0 ≤ Y' := tsum_nonneg hgy_nn
  obtain ⟨hrem_sum, hrem_tsum⟩ := summable_wickRem_tail hr hf hg
  have hsplit_wc : banachHidaDistNormSq s q (wickConv f g) =
      ‖wickConv f g 0‖ ^ 2 + ∑' γ : ℕ →₀ ℕ,
        if γ = 0 then 0 else ‖wickConv f g γ‖ ^ 2 * hidaDualWeight s q γ := by
    rw [banachHidaDistNormSq_apply, ← tsum_split_zero hwc_sum, hidaDualWeight_zero, mul_one]
  have hwc0 : ‖wickConv f g 0‖ ^ 2 ≤ A ^ 2 * B ^ 2 := by
    have h0 : wickConv f g 0 = f 0 * g 0 := by simp [wickConv_apply]
    rw [h0]; exact (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) 2).trans_eq (by rw [mul_pow])
  by_cases hk2 : 2 ≤ k
  · let δ : ℝ := (2 : ℝ) ^ (-k)
    have hδ : 0 < δ := Real.rpow_pos_of_pos two_pos (-k)
    have htail_bound : ∀ γ : ℕ →₀ ℕ,
        (if γ = 0 then 0 else ‖wickConv f g γ‖ ^ 2 * hidaDualWeight s q γ) ≤
          (1 + δ) * (A ^ 2 * gy γ + B ^ 2 * fx γ) +
            (1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) * (4 : ℝ) ^ (-(k - 1)) *
              ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
                (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                  (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2) := by
      intro γ
      by_cases hγ : γ = 0
      · simp only [hγ, ↓reduceIte, fx, gy, mul_zero, add_zero, zero_add]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ab _ ↦ mul_nonneg
          (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.1))
          (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.2)))
      · simp only [hγ, ↓reduceIte, fx, gy]
        rw [wickConv_eq_split f g hγ]
        have htri : ‖f 0 * g γ + f γ * g 0 + wickRem f g γ‖ ^ 2 ≤
            (1 + δ) * ‖f 0 * g γ + f γ * g 0‖ ^ 2 + (1 + δ⁻¹) * ‖wickRem f g γ‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (norm_add_sq_weighted hδ)
        have hlin : (1 + δ) * ‖f 0 * g γ + f γ * g 0‖ ^ 2 * hidaDualWeight s q γ ≤
            (1 + δ) * (A ^ 2 * (‖g γ‖ ^ 2 * hidaDualWeight r p γ) +
              B ^ 2 * (‖f γ‖ ^ 2 * hidaDualWeight r p γ)) := by
          have h1 := linear_term_le hr hrs hpq f g γ
          have htwoN2 : 2 ≤ (twoN γ : ℝ) := by
            have : 1 ≤ miLen γ := miLen_pos_iff.mpr hγ
            exact_mod_cast (by norm_num : 2 ≤ 2 ^ 1).trans
              ((Nat.pow_le_pow_right (by norm_num) this).trans (two_pow_miLen_le_twoN γ))
          have hpow2 : (twoN γ : ℝ) ^ (-(q - p)) ≤ 1 / 2 := by
            calc (twoN γ : ℝ) ^ (-(q - p))
                ≤ (twoN γ : ℝ) ^ (-1 : ℝ) := twoN_rpow_mono (by linarith)
              _ ≤ (2 : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_nonpos two_pos htwoN2 (by norm_num)
              _ = 1 / 2 := by norm_num
          have hnn : 0 ≤ A ^ 2 * (‖g γ‖ ^ 2 * hidaDualWeight r p γ) +
              B ^ 2 * (‖f γ‖ ^ 2 * hidaDualWeight r p γ) := add_nonneg
            (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr γ)))
            (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr γ)))
          calc (1 + δ) * ‖f 0 * g γ + f γ * g 0‖ ^ 2 * hidaDualWeight s q γ
              = (1 + δ) * (‖f 0 * g γ + f γ * g 0‖ ^ 2 * hidaDualWeight s q γ) := by ring
            _ ≤ (1 + δ) * (2 * (twoN γ : ℝ) ^ (-(q - p)) *
                  (A ^ 2 * (‖g γ‖ ^ 2 * hidaDualWeight r p γ) +
                    B ^ 2 * (‖f γ‖ ^ 2 * hidaDualWeight r p γ))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ (1 + δ) * (2 * (1 / 2) *
                  (A ^ 2 * (‖g γ‖ ^ 2 * hidaDualWeight r p γ) +
                    B ^ 2 * (‖f γ‖ ^ 2 * hidaDualWeight r p γ))) := by gcongr
            _ = _ := by ring
        have hrem : (1 + δ⁻¹) * ‖wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ ≤
            (1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) * (4 : ℝ) ^ (-(k - 1)) *
              ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
                (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                  (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2) := by
          rcases le_or_gt (miLen γ) 1 with hle | hge
          · rw [wickRem_eq_zero_of_miLen_le_one f g hle, norm_zero, zero_pow two_ne_zero, mul_zero,
              zero_mul]
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ab _ ↦ mul_nonneg
              (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.1))
              (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.2)))
          · have h1 := wickRem_term_le hr hrs hpq f g γ
            have htwoN4 : (4 : ℝ) ≤ (twoN γ : ℝ) := by
              exact_mod_cast (by norm_num : 4 ≤ 2 ^ 2).trans
                ((Nat.pow_le_pow_right (by norm_num) hge).trans (two_pow_miLen_le_twoN γ))
            have hpow4 : (twoN γ : ℝ) ^ (-(q - p)) ≤ (4 : ℝ) ^ (-(k - 1)) :=
              (twoN_rpow_mono (by linarith : -(q - p) ≤ -(k - 1))).trans
                (Real.rpow_le_rpow_of_nonpos (by norm_num) htwoN4 (by linarith))
            have hsum_nn : 0 ≤
                ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
                  (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                    (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2) :=
              Finset.sum_nonneg fun ab _ ↦ mul_nonneg
                (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.1))
                (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.2))
            calc (1 + δ⁻¹) * ‖wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ
                = (1 + δ⁻¹) * (‖wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ) := by ring
              _ ≤ (1 + δ⁻¹) * ((4 : ℝ) ^ (-12 : ℝ) * (twoN γ : ℝ) ^ (-(q - p)) *
                    ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
                      (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                        (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2)) :=
                  mul_le_mul_of_nonneg_left h1 (by positivity)
              _ ≤ (1 + δ⁻¹) * ((4 : ℝ) ^ (-12 : ℝ) * (4 : ℝ) ^ (-(k - 1)) *
                    ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
                      (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                        (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2)) := by gcongr
              _ = _ := by ring
        calc ‖f 0 * g γ + f γ * g 0 + wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ
            ≤ ((1 + δ) * ‖f 0 * g γ + f γ * g 0‖ ^ 2 + (1 + δ⁻¹) * ‖wickRem f g γ‖ ^ 2) *
                hidaDualWeight s q γ :=
              mul_le_mul_of_nonneg_right htri (hidaDualWeight_nonneg hs γ)
          _ = (1 + δ) * ‖f 0 * g γ + f γ * g 0‖ ^ 2 * hidaDualWeight s q γ +
                (1 + δ⁻¹) * ‖wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ := by ring
          _ ≤ _ := add_le_add hlin hrem
    have hdom_sum : Summable (fun γ : ℕ →₀ ℕ ↦
        (1 + δ) * (A ^ 2 * gy γ + B ^ 2 * fx γ) +
          (1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) * (4 : ℝ) ^ (-(k - 1)) *
            ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
              (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2)) :=
      (((hgy_sum.mul_left (A ^ 2)).add (hfx_sum.mul_left (B ^ 2))).mul_left (1 + δ)).add
        (hrem_sum.mul_left ((1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) * (4 : ℝ) ^ (-(k - 1))))
    have htail_lhs_sum : Summable (fun γ : ℕ →₀ ℕ ↦
        if γ = 0 then 0 else ‖wickConv f g γ‖ ^ 2 * hidaDualWeight s q γ) :=
      hwc_sum.of_nonneg_of_le (fun γ ↦ by
        split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hs γ)])
        fun γ ↦ by split_ifs; exacts [mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hs γ), le_rfl]
    have htsum_tail := htail_lhs_sum.tsum_le_tsum htail_bound hdom_sum
    have hdom_eq : (∑' γ : ℕ →₀ ℕ,
        ((1 + δ) * (A ^ 2 * gy γ + B ^ 2 * fx γ) +
          (1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) * (4 : ℝ) ^ (-(k - 1)) *
            ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
              (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2))) =
        (1 + δ) * (A ^ 2 * Y' + B ^ 2 * X') +
          (1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) * (4 : ℝ) ^ (-(k - 1)) *
            ∑' γ : ℕ →₀ ℕ,
              ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
                (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                  (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2) := by
      rw [Summable.tsum_add (((hgy_sum.mul_left (A ^ 2)).add (hfx_sum.mul_left (B ^ 2))).mul_left _)
          (hrem_sum.mul_left _),
        tsum_mul_left, Summable.tsum_add (hgy_sum.mul_left _) (hfx_sum.mul_left _),
        tsum_mul_left, tsum_mul_left, tsum_mul_left]
    have h412 : (4 : ℝ) ^ (-12 : ℝ) ≤ 1 / 4 := by
      calc (4 : ℝ) ^ (-12 : ℝ) ≤ (4 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 1 / 4 := by norm_num
    have hrem_coef : (1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) * (4 : ℝ) ^ (-(k - 1)) ≤ 1 := by
      have h1 : δ⁻¹ = (2 : ℝ) ^ k := by dsimp [δ]; rw [← Real.rpow_neg two_pos.le, neg_neg]
      have h2 : (4 : ℝ) ^ (-(k - 1)) = (2 : ℝ) ^ (2 - 2 * k) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
        congr 1; ring
      have h3 : (1 + (2 : ℝ) ^ k) * (4 : ℝ) ^ (-(k - 1)) ≤ 4 := by
        rw [h2]
        have h4k : (2 : ℝ) ^ (2 - 2 * k) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h5k : (2 : ℝ) ^ k * (2 : ℝ) ^ (2 - 2 * k) = (2 : ℝ) ^ (2 - k) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        have h6k : (2 : ℝ) ^ (2 - k) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
        calc (1 + (2 : ℝ) ^ k) * (2 : ℝ) ^ (2 - 2 * k)
            = (2 : ℝ) ^ (2 - 2 * k) + (2 : ℝ) ^ k * (2 : ℝ) ^ (2 - 2 * k) := by ring
          _ ≤ 1 / 4 + 1 := by
            linarith [h4k.trans_eq (by norm_num : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4), h5k ▸ h6k]
          _ ≤ 4 := by norm_num
      rw [h1]
      calc (1 + (2 : ℝ) ^ k) * (4 : ℝ) ^ (-12 : ℝ) * (4 : ℝ) ^ (-(k - 1))
          = ((1 + (2 : ℝ) ^ k) * (4 : ℝ) ^ (-(k - 1))) * (4 : ℝ) ^ (-12 : ℝ) := by ring
        _ ≤ 4 * (1 / 4) := by gcongr
        _ = 1 := by norm_num
    have hM := one_add_two_rpow_neg_le_tsum_twoN hk
    have hfinal : banachHidaDistNormSq s q (wickConv f g) ≤
        (1 + δ) * banachHidaDistNormSq r p f * banachHidaDistNormSq r p g := by
      rw [hsplit_wc, hnorm_f, hnorm_g]
      have hsub1 := htsum_tail.trans_eq hdom_eq
      have hsub2 : (1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) * (4 : ℝ) ^ (-(k - 1)) *
          (∑' γ : ℕ →₀ ℕ,
            ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
              (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2)) ≤ X' * Y' := by
        calc _ ≤ 1 * (X' * Y') := mul_le_mul hrem_coef hrem_tsum (tsum_nonneg fun _ ↦
              Finset.sum_nonneg fun ab _ ↦ mul_nonneg
                (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.1))
                (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.2))) (by positivity)
          _ = X' * Y' := one_mul _
      have hA2B2 : A ^ 2 * B ^ 2 ≤ (1 + δ) * (A ^ 2 * B ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      have hXY : X' * Y' ≤ (1 + δ) * (X' * Y') :=
        le_mul_of_one_le_left (mul_nonneg hX'_nn hY'_nn) (by linarith)
      linarith
    exact hfinal.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (banachHidaDistNormSq_nonneg hr f))
      (banachHidaDistNormSq_nonneg hr g))
  · have hk_le : k ≤ 2 := le_of_not_ge hk2
    let δ : ℝ := 1 / 100
    have hδ : 0 < δ := by norm_num
    let u : (ℕ →₀ ℕ) → ℝ := fun γ ↦
      if γ = 0 then 0 else
        A * (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ)) +
          B * (‖f γ‖ * Real.sqrt (hidaDualWeight r p γ))
    have hu_sq : ∀ γ : ℕ →₀ ℕ,
        u γ ^ 2 ≤ 2 * (A ^ 2 * gy γ + B ^ 2 * fx γ) := fun γ ↦ by
      by_cases hγ : γ = 0
      · simp [u, hγ, fx, gy]
      · simp only [u, fx, gy, hγ, ↓reduceIte]
        have heq1 : (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ)) ^ 2 =
            ‖g γ‖ ^ 2 * hidaDualWeight r p γ := by
          rw [mul_pow, Real.sq_sqrt (hidaDualWeight_nonneg hr γ)]
        have heq2 : (‖f γ‖ * Real.sqrt (hidaDualWeight r p γ)) ^ 2 =
            ‖f γ‖ ^ 2 * hidaDualWeight r p γ := by
          rw [mul_pow, Real.sq_sqrt (hidaDualWeight_nonneg hr γ)]
        nlinarith [sq_nonneg (A * (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ)) -
            B * (‖f γ‖ * Real.sqrt (hidaDualWeight r p γ)))]
    have hu_sum : Summable (fun γ : ℕ →₀ ℕ ↦ u γ ^ 2) :=
      (((hgy_sum.mul_left (A ^ 2)).add (hfx_sum.mul_left (B ^ 2))).mul_left 2).of_nonneg_of_le
        (fun _ ↦ sq_nonneg _) hu_sq
    have hu_tsum_le : ∑' γ : ℕ →₀ ℕ, u γ ^ 2 ≤ (A * Real.sqrt Y' + B * Real.sqrt X') ^ 2 := by
      refine hu_sum.tsum_le_of_sum_le fun S ↦ ?_
      let S' := S.filter (· ≠ 0)
      have hS' : ∑ γ ∈ S, u γ ^ 2 = ∑ γ ∈ S', u γ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not S (· ≠ 0)]
        have h0 : ∑ γ ∈ S.filter (fun γ ↦ ¬ γ ≠ 0), u γ ^ 2 = 0 :=
          Finset.sum_eq_zero fun γ hγ ↦ by
            have := (Finset.mem_filter.mp hγ).2
            simp [u, not_not.mp this]
        rw [h0, add_zero]
      rw [hS']
      have h_exp : ∑ γ ∈ S', u γ ^ 2 =
          A ^ 2 * ∑ γ ∈ S', gy γ +
            2 * A * B * ∑ γ ∈ S',
              (‖f γ‖ * Real.sqrt (hidaDualWeight r p γ)) *
                (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ)) +
            B ^ 2 * ∑ γ ∈ S', fx γ := by
        have hterm : ∀ γ ∈ S', u γ ^ 2 =
            A ^ 2 * gy γ +
              2 * A * B * ((‖f γ‖ * Real.sqrt (hidaDualWeight r p γ)) *
                (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ))) +
              B ^ 2 * fx γ := fun γ hγ ↦ by
          have hγ0 : γ ≠ 0 := (Finset.mem_filter.mp hγ).2
          simp only [u, fx, gy, hγ0, ↓reduceIte]
          rw [show (A * (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ)) +
                B * (‖f γ‖ * Real.sqrt (hidaDualWeight r p γ))) ^ 2 =
              A ^ 2 * (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ)) ^ 2 +
                2 * A * B * ((‖f γ‖ * Real.sqrt (hidaDualWeight r p γ)) *
                  (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ))) +
                B ^ 2 * (‖f γ‖ * Real.sqrt (hidaDualWeight r p γ)) ^ 2 by ring,
            mul_pow, mul_pow, Real.sq_sqrt (hidaDualWeight_nonneg hr γ)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S'
        (fun γ ↦ ‖f γ‖ * Real.sqrt (hidaDualWeight r p γ))
        (fun γ ↦ ‖g γ‖ * Real.sqrt (hidaDualWeight r p γ))
      have hSfx : ∑ γ ∈ S', (‖f γ‖ * Real.sqrt (hidaDualWeight r p γ)) ^ 2 = ∑ γ ∈ S', fx γ :=
        Finset.sum_congr rfl fun γ hγ ↦ by
          have hγ0 : γ ≠ 0 := (Finset.mem_filter.mp hγ).2
          simp only [fx, hγ0, ↓reduceIte, mul_pow, Real.sq_sqrt (hidaDualWeight_nonneg hr γ)]
      have hSgy : ∑ γ ∈ S', (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ)) ^ 2 = ∑ γ ∈ S', gy γ :=
        Finset.sum_congr rfl fun γ hγ ↦ by
          have hγ0 : γ ≠ 0 := (Finset.mem_filter.mp hγ).2
          simp only [gy, hγ0, ↓reduceIte, mul_pow, Real.sq_sqrt (hidaDualWeight_nonneg hr γ)]
      rw [hSfx, hSgy] at hcs
      have hfx_bd : ∑ γ ∈ S', fx γ ≤ X' := hfx_sum.sum_le_tsum S' fun _ _ ↦ hfx_nn _
      have hgy_bd : ∑ γ ∈ S', gy γ ≤ Y' := hgy_sum.sum_le_tsum S' fun _ _ ↦ hgy_nn _
      have hxy_cs : ∑ γ ∈ S',
          (‖f γ‖ * Real.sqrt (hidaDualWeight r p γ)) *
            (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ)) ≤
          Real.sqrt X' * Real.sqrt Y' := by
        have hprod_nn : 0 ≤ ∑ γ ∈ S',
            (‖f γ‖ * Real.sqrt (hidaDualWeight r p γ)) *
              (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ)) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have hsq' : (∑ γ ∈ S',
            (‖f γ‖ * Real.sqrt (hidaDualWeight r p γ)) *
              (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ))) ^ 2 ≤
            (Real.sqrt X' * Real.sqrt Y') ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hX'_nn, Real.sq_sqrt hY'_nn]
          exact hcs.trans (mul_le_mul hfx_bd hgy_bd (Finset.sum_nonneg fun _ _ ↦ hgy_nn _) hX'_nn)
        exact le_of_pow_le_pow_left₀ two_ne_zero
          (mul_nonneg (Real.sqrt_nonneg X') (Real.sqrt_nonneg Y')) hsq'
      rw [h_exp]
      have hA_nn : 0 ≤ A := norm_nonneg _
      have hB_nn : 0 ≤ B := norm_nonneg _
      have h1 : A ^ 2 * ∑ γ ∈ S', gy γ ≤ A ^ 2 * Y' :=
        mul_le_mul_of_nonneg_left hgy_bd (sq_nonneg _)
      have h2 : 2 * A * B * ∑ γ ∈ S',
          (‖f γ‖ * Real.sqrt (hidaDualWeight r p γ)) *
            (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ)) ≤
          2 * A * B * (Real.sqrt X' * Real.sqrt Y') :=
        mul_le_mul_of_nonneg_left hxy_cs (by positivity)
      have h3 : B ^ 2 * ∑ γ ∈ S', fx γ ≤ B ^ 2 * X' :=
        mul_le_mul_of_nonneg_left hfx_bd (sq_nonneg _)
      calc A ^ 2 * ∑ γ ∈ S', gy γ +
            2 * A * B * ∑ γ ∈ S',
              (‖f γ‖ * Real.sqrt (hidaDualWeight r p γ)) *
                (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ)) +
            B ^ 2 * ∑ γ ∈ S', fx γ
          ≤ A ^ 2 * Y' + 2 * A * B * (Real.sqrt X' * Real.sqrt Y') + B ^ 2 * X' := by linarith
        _ = (A * Real.sqrt Y' + B * Real.sqrt X') ^ 2 := by
            rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hX'_nn, Real.sq_sqrt hY'_nn]; ring
    have htail_bound : ∀ γ : ℕ →₀ ℕ,
        (if γ = 0 then 0 else ‖wickConv f g γ‖ ^ 2 * hidaDualWeight s q γ) ≤
          (1 + δ) * u γ ^ 2 +
            (1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) *
              ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
                (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                  (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2) := by
      intro γ
      by_cases hγ : γ = 0
      · simp only [hγ, ↓reduceIte, u, zero_pow two_ne_zero, mul_zero, zero_add]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun ab _ ↦ mul_nonneg
          (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.1))
          (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.2)))
      · simp only [hγ, ↓reduceIte, u]
        rw [wickConv_eq_split f g hγ]
        have htri : ‖f 0 * g γ + f γ * g 0 + wickRem f g γ‖ ^ 2 ≤
            (1 + δ) * ‖f 0 * g γ + f γ * g 0‖ ^ 2 + (1 + δ⁻¹) * ‖wickRem f g γ‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (norm_add_sq_weighted hδ)
        have hlin : (1 + δ) * ‖f 0 * g γ + f γ * g 0‖ ^ 2 * hidaDualWeight s q γ ≤
            (1 + δ) * (A * (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ)) +
              B * (‖f γ‖ * Real.sqrt (hidaDualWeight r p γ))) ^ 2 := by
          have hw : hidaDualWeight s q γ ≤ hidaDualWeight r p γ :=
            hidaDualWeight_anti hr hrs hpq γ
          have h1 : ‖f 0 * g γ + f γ * g 0‖ * Real.sqrt (hidaDualWeight s q γ) ≤
              A * (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ)) +
                B * (‖f γ‖ * Real.sqrt (hidaDualWeight r p γ)) := by
            have hn : ‖f 0 * g γ + f γ * g 0‖ ≤ A * ‖g γ‖ + B * ‖f γ‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _)
                ((norm_mul_le _ _).trans_eq (mul_comm _ _)))
            calc ‖f 0 * g γ + f γ * g 0‖ * Real.sqrt (hidaDualWeight s q γ)
                ≤ (A * ‖g γ‖ + B * ‖f γ‖) * Real.sqrt (hidaDualWeight r p γ) :=
                  mul_le_mul hn (Real.sqrt_le_sqrt hw) (Real.sqrt_nonneg _) (by positivity)
              _ = _ := by ring
          have h2 : ‖f 0 * g γ + f γ * g 0‖ ^ 2 * hidaDualWeight s q γ ≤
              (A * (‖g γ‖ * Real.sqrt (hidaDualWeight r p γ)) +
                B * (‖f γ‖ * Real.sqrt (hidaDualWeight r p γ))) ^ 2 := by
            have hsq := pow_le_pow_left₀ (by positivity) h1 2
            rwa [mul_pow, Real.sq_sqrt (hidaDualWeight_nonneg hs γ)] at hsq
          calc (1 + δ) * ‖f 0 * g γ + f γ * g 0‖ ^ 2 * hidaDualWeight s q γ
              = (1 + δ) * (‖f 0 * g γ + f γ * g 0‖ ^ 2 * hidaDualWeight s q γ) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
        have hrem : (1 + δ⁻¹) * ‖wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ ≤
            (1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) *
              ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
                (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                  (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2) := by
          have h1 := wickRem_term_le hr hrs hpq f g γ
          have hpow1 : (twoN γ : ℝ) ^ (-(q - p)) ≤ 1 := twoN_rpow_le_one (by linarith)
          have hsum_nn : 0 ≤
              ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
                (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                  (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2) :=
            Finset.sum_nonneg fun ab _ ↦ mul_nonneg
              (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.1))
              (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.2))
          calc (1 + δ⁻¹) * ‖wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ
              = (1 + δ⁻¹) * (‖wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ) := by ring
            _ ≤ (1 + δ⁻¹) * ((4 : ℝ) ^ (-12 : ℝ) * (twoN γ : ℝ) ^ (-(q - p)) *
                  ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
                    (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                      (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ (1 + δ⁻¹) * ((4 : ℝ) ^ (-12 : ℝ) * 1 *
                  ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
                    (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                      (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2)) := by gcongr
            _ = _ := by ring
        calc ‖f 0 * g γ + f γ * g 0 + wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ
            ≤ ((1 + δ) * ‖f 0 * g γ + f γ * g 0‖ ^ 2 + (1 + δ⁻¹) * ‖wickRem f g γ‖ ^ 2) *
                hidaDualWeight s q γ :=
              mul_le_mul_of_nonneg_right htri (hidaDualWeight_nonneg hs γ)
          _ = (1 + δ) * ‖f 0 * g γ + f γ * g 0‖ ^ 2 * hidaDualWeight s q γ +
                (1 + δ⁻¹) * ‖wickRem f g γ‖ ^ 2 * hidaDualWeight s q γ := by ring
          _ ≤ _ := add_le_add hlin hrem
    have hdom_sum : Summable (fun γ : ℕ →₀ ℕ ↦
        (1 + δ) * u γ ^ 2 +
          (1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) *
            ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
              (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2)) :=
      (hu_sum.mul_left (1 + δ)).add (hrem_sum.mul_left ((1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ)))
    have htail_lhs_sum : Summable (fun γ : ℕ →₀ ℕ ↦
        if γ = 0 then 0 else ‖wickConv f g γ‖ ^ 2 * hidaDualWeight s q γ) :=
      hwc_sum.of_nonneg_of_le (fun γ ↦ by
        split_ifs <;> [exact le_rfl; exact mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hs γ)])
        fun γ ↦ by split_ifs; exacts [mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hs γ), le_rfl]
    have htsum_tail := htail_lhs_sum.tsum_le_tsum htail_bound hdom_sum
    have hdom_eq : (∑' γ : ℕ →₀ ℕ,
        ((1 + δ) * u γ ^ 2 +
          (1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) *
            ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
              (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2))) =
        (1 + δ) * (∑' γ : ℕ →₀ ℕ, u γ ^ 2) +
          (1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) *
            ∑' γ : ℕ →₀ ℕ,
              ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
                (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                  (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2) := by
      rw [Summable.tsum_add (hu_sum.mul_left _) (hrem_sum.mul_left _), tsum_mul_left, tsum_mul_left]
    have halg : A ^ 2 * B ^ 2 + (A * Real.sqrt Y' + B * Real.sqrt X') ^ 2 ≤
        (4 / 3 : ℝ) * (A ^ 2 + X') * (B ^ 2 + Y') := by
      have hid : 4 * (A ^ 2 + X') * (B ^ 2 + Y') -
          3 * (A ^ 2 * B ^ 2 + (A * Real.sqrt Y' + B * Real.sqrt X') ^ 2) =
          (A * B - 2 * (Real.sqrt X' * Real.sqrt Y')) ^ 2 +
            (A * Real.sqrt Y' - B * Real.sqrt X') ^ 2 := by
        simp only [sub_sq, add_sq, mul_pow, Real.sq_sqrt hX'_nn, Real.sq_sqrt hY'_nn]
        ring
      have hpos : 0 ≤ 4 * (A ^ 2 + X') * (B ^ 2 + Y') -
          3 * (A ^ 2 * B ^ 2 + (A * Real.sqrt Y' + B * Real.sqrt X') ^ 2) := by
        rw [hid]; positivity
      linarith
    have hrem_coef : (1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) ≤ (1 / 100 : ℝ) := by
      have h4 : (4 : ℝ) ^ (-12 : ℝ) = ((4 : ℝ) ^ (12 : ℕ))⁻¹ := by
        rw [show (-12 : ℝ) = -((12 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]
      rw [h4]; dsimp [δ]; norm_num
    have hrem_nn : 0 ≤ ∑' γ : ℕ →₀ ℕ,
        ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
          (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
            (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2) :=
      tsum_nonneg fun _ ↦ Finset.sum_nonneg fun ab _ ↦ mul_nonneg
        (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.1))
        (mul_nonneg (sq_nonneg _) (hidaDualWeight_nonneg hr ab.2))
    have hrem_bound : (1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) *
        (∑' γ : ℕ →₀ ℕ,
          ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
            (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
              (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2)) ≤
        (1 / 100 : ℝ) * (A ^ 2 + X') * (B ^ 2 + Y') := by
      have hXY : X' * Y' ≤ (A ^ 2 + X') * (B ^ 2 + Y') :=
        mul_le_mul (le_add_of_nonneg_left (sq_nonneg _)) (le_add_of_nonneg_left (sq_nonneg _))
          hY'_nn (by positivity)
      exact (mul_le_mul hrem_coef hrem_tsum hrem_nn (by norm_num)).trans
        ((mul_le_mul_of_nonneg_left hXY (by norm_num)).trans_eq (by ring))
    have hM := le_tsum_twoN_of_le_two hk hk_le
    have hfinal : banachHidaDistNormSq s q (wickConv f g) ≤
        (101 / 72 : ℝ) * banachHidaDistNormSq r p f * banachHidaDistNormSq r p g := by
      rw [hsplit_wc, hnorm_f, hnorm_g]
      have hsub1 := htsum_tail.trans_eq hdom_eq
      have hsub2 : (1 + δ) * ∑' γ : ℕ →₀ ℕ, u γ ^ 2 ≤
          (1 + δ) * (A * Real.sqrt Y' + B * Real.sqrt X') ^ 2 :=
        mul_le_mul_of_nonneg_left hu_tsum_le (by positivity)
      have hA2B2 : A ^ 2 * B ^ 2 ≤ (1 + δ) * (A ^ 2 * B ^ 2) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      have hprod_nn : 0 ≤ (A ^ 2 + X') * (B ^ 2 + Y') := by positivity
      calc ‖wickConv f g 0‖ ^ 2 +
            (∑' γ : ℕ →₀ ℕ, if γ = 0 then 0 else ‖wickConv f g γ‖ ^ 2 * hidaDualWeight s q γ)
          ≤ (1 + δ) * (A ^ 2 * B ^ 2) +
              ((1 + δ) * (A * Real.sqrt Y' + B * Real.sqrt X') ^ 2 +
                (1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) *
                  (∑' γ : ℕ →₀ ℕ,
                    ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
                      (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                        (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2))) :=
            add_le_add (hwc0.trans hA2B2) (hsub1.trans (add_le_add hsub2 le_rfl))
        _ = (1 + δ) * (A ^ 2 * B ^ 2 + (A * Real.sqrt Y' + B * Real.sqrt X') ^ 2) +
              (1 + δ⁻¹) * (4 : ℝ) ^ (-12 : ℝ) *
                (∑' γ : ℕ →₀ ℕ,
                  ∑ ab ∈ (Finset.antidiagonal γ).filter (fun q ↦ q.1 ≠ 0 ∧ q.2 ≠ 0),
                    (‖f ab.1‖ ^ 2 * hidaDualWeight r p ab.1) *
                      (‖g ab.2‖ ^ 2 * hidaDualWeight r p ab.2)) := by ring
        _ ≤ (1 + δ) * ((4 / 3 : ℝ) * (A ^ 2 + X') * (B ^ 2 + Y')) +
              (1 / 100 : ℝ) * (A ^ 2 + X') * (B ^ 2 + Y') :=
            add_le_add (mul_le_mul_of_nonneg_left halg (by positivity)) hrem_bound
        _ ≤ (101 / 72 : ℝ) * (A ^ 2 + X') * (B ^ 2 + Y') := by
            dsimp [δ]; nlinarith
    exact hfinal.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (banachHidaDistNormSq_nonneg hr f))
      (banachHidaDistNormSq_nonneg hr g))

private lemma exists_common_inHidaDistHilbert (F G : HidaDistSpace) :
    ∃ k : ℕ, InHidaDistHilbert ((k + 2 : ℕ) : ℝ) (k : ℝ) (hidaDistCoeff F) ∧
      InHidaDistHilbert ((k + 2 : ℕ) : ℝ) (k : ℝ) (hidaDistCoeff G) := by
  obtain ⟨k₁, hF⟩ := exists_inHidaDistHilbert_of_strongDual F
  obtain ⟨k₂, hG⟩ := exists_inHidaDistHilbert_of_strongDual G
  let k := max k₁ k₂
  have hr₁ : (2 : ℝ) ≤ ((k₁ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k₁ + 2)
  have hr₂ : (2 : ℝ) ≤ ((k₂ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k₂ + 2)
  have hrk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
  refine ⟨k, ?_, ?_⟩
  · exact (hF.mono_r hr₁ (by exact_mod_cast Nat.add_le_add_right (le_max_left k₁ k₂) 2)).mono_p
      hrk (by exact_mod_cast le_max_left k₁ k₂)
  · exact (hG.mono_r hr₂ (by exact_mod_cast Nat.add_le_add_right (le_max_right k₁ k₂) 2)).mono_p
      hrk (by exact_mod_cast le_max_right k₁ k₂)

/-- The Wick product `F ◇ G` on the Hida distribution space `(FS)'`. -/
noncomputable def wickProdDist (F G : HidaDistSpace) : HidaDistSpace :=
  let k := Classical.choose (exists_common_inHidaDistHilbert F G)
  have hk := Classical.choose_spec (exists_common_inHidaDistHilbert F G)
  have hr : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
  have hp : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hconv : InHidaDistHilbert ((k + 2 : ℕ) : ℝ) (k : ℝ)
      (wickConv (hidaDistCoeff F) (hidaDistCoeff G)) :=
    inBanachHidaDist_real_iff.mp <|
      wickConv_inBanachHidaDist_of_le hr le_rfl le_rfl
        (inBanachHidaDist_real_iff.mpr hk.1) (inBanachHidaDist_real_iff.mpr hk.2)
  hidaDistOfCoeff (wickConv (hidaDistCoeff F) (hidaDistCoeff G)) hr hp hconv

@[simp]
theorem hidaDistCoeff_wickProdDist (F G : HidaDistSpace) (α : ℕ →₀ ℕ) :
    hidaDistCoeff (wickProdDist F G) α = wickConv (hidaDistCoeff F) (hidaDistCoeff G) α :=
  congrFun (hidaDistCoeff_hidaDistOfCoeff _ _ _ _) α

theorem wickProdDist_comm (F G : HidaDistSpace) : wickProdDist F G = wickProdDist G F := by
  apply HidaDistSpace.ext_coeff
  intro α
  rw [hidaDistCoeff_wickProdDist, hidaDistCoeff_wickProdDist, wickConv_comm]

theorem wickProdDist_inHidaDistHilbert_of_le {r s p q : ℝ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (hpq : p ≤ q)
    {F G : HidaDistSpace} (hF : InHidaDistHilbert r p (hidaDistCoeff F))
    (hG : InHidaDistHilbert r p (hidaDistCoeff G)) :
    InHidaDistHilbert s q (hidaDistCoeff (wickProdDist F G)) := by
  rw [← inBanachHidaDist_real_iff]
  have heq : hidaDistCoeff (wickProdDist F G) = wickConv (hidaDistCoeff F) (hidaDistCoeff G) :=
    funext (hidaDistCoeff_wickProdDist F G)
  rw [heq]
  exact wickConv_inBanachHidaDist_of_le hr hrs hpq
    (inBanachHidaDist_real_iff.mpr hF) (inBanachHidaDist_real_iff.mpr hG)

theorem wickProdDist_inHidaDistHilbert {r s p k q : ℝ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (hk : 1 < k) (hq : p - 1 + k ≤ q)
    {F G : HidaDistSpace} (hF : InHidaDistHilbert r p (hidaDistCoeff F))
    (hG : InHidaDistHilbert r p (hidaDistCoeff G)) :
    InHidaDistHilbert s q (hidaDistCoeff (wickProdDist F G)) :=
  wickProdDist_inHidaDistHilbert_of_le hr hrs (by linarith) hF hG

theorem hidaDistNormSq_wickProdDist_le {r s p k q : ℝ}
    (hr : 2 ≤ r) (hrs : r ≤ s) (hk : 1 < k) (hq : p - 1 + k ≤ q)
    {F G : HidaDistSpace} (hF : InHidaDistHilbert r p (hidaDistCoeff F))
    (hG : InHidaDistHilbert r p (hidaDistCoeff G)) :
    hidaDistNormSq s q (hidaDistCoeff (wickProdDist F G)) ≤
      (∑' γ : ℕ →₀ ℕ, (twoN γ : ℝ) ^ (-k)) *
        hidaDistNormSq r p (hidaDistCoeff F) * hidaDistNormSq r p (hidaDistCoeff G) := by
  rw [← banachHidaDistNormSq_real, ← banachHidaDistNormSq_real, ← banachHidaDistNormSq_real]
  have heq : hidaDistCoeff (wickProdDist F G) = wickConv (hidaDistCoeff F) (hidaDistCoeff G) :=
    funext (hidaDistCoeff_wickProdDist F G)
  rw [heq]
  exact banachHidaDistNormSq_wickConv_le hr hrs hk hq
    (inBanachHidaDist_real_iff.mpr hF) (inBanachHidaDist_real_iff.mpr hG)

/-- Recursive `n`-th Wick power `F^◇n` on `HidaDistSpace`. -/
noncomputable def wickPowDist (F : HidaDistSpace) : ℕ → HidaDistSpace
  | 0 => hidaBasisDist 0
  | n + 1 => wickProdDist F (wickPowDist F n)

@[simp]
theorem wickPowDist_zero (F : HidaDistSpace) : wickPowDist F 0 = hidaBasisDist 0 := (rfl)

theorem wickPowDist_succ (F : HidaDistSpace) (n : ℕ) :
    wickPowDist F (n + 1) = wickProdDist F (wickPowDist F n) := (rfl)

@[simp]
theorem hidaDistCoeff_wickPowDist (F : HidaDistSpace) (n : ℕ) (α : ℕ →₀ ℕ) :
    hidaDistCoeff (wickPowDist F n) α = wickPow (hidaDistCoeff F) n α := by
  induction n generalizing α with
  | zero =>
    rw [wickPowDist_zero, hidaDistCoeff_hidaBasisDist, Pi.single_apply, wickPow_zero]
  | succ n ih =>
    rw [wickPowDist_succ, hidaDistCoeff_wickProdDist, wickPow_succ, wickConv_apply, wickConv_apply]
    exact Finset.sum_congr rfl fun ab _ ↦ by rw [ih]

/-- **Corollary 1.1 (Wick powers in `X ⊗ (FS)_{-s, -q}`, `p ≤ q`)**: for `n ≥ 1`, `2 ≤ r ≤ s`,
and `p ≤ q`, `f ∈ X ⊗ (FS)_{-r, -p}` implies `f^◇n ∈ X ⊗ (FS)_{-s, -q}`. -/
theorem wickPow_inBanachHidaDist_of_le {X : Type*} [NormedRing X] {r s p q : ℝ}
    (hr : 2 ≤ r) (hrs : r ≤ s) {n : ℕ} (hn : 1 ≤ n) (hpq : p ≤ q)
    {f : (ℕ →₀ ℕ) → X} (hf : InBanachHidaDist r p f) :
    InBanachHidaDist s q (wickPow f n) := by
  have hs : 2 ≤ s := hr.trans hrs
  have hf_sq : InBanachHidaDist s q f := (hf.mono_r hr hrs).mono_p hs hpq
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simpa [wickPow_one] using hf_sq
    · rw [wickPow_succ]
      exact wickConv_inBanachHidaDist_of_le hs le_rfl le_rfl hf_sq (ih hm')

/-- **Corollary 1.1 (`\label{wick power}`, `q > p + 1`)**: for `n ≥ 1`, `2 ≤ r ≤ s`, and
`p + 1 < q`, `f ∈ X ⊗ (FS)_{-r, -p}` implies `f^◇n ∈ X ⊗ (FS)_{-s, -q}`. -/
theorem wickPow_inBanachHidaDist {X : Type*} [NormedRing X] {r s p q : ℝ}
    (hr : 2 ≤ r) (hrs : r ≤ s) {n : ℕ} (hn : 1 ≤ n) (hpq : p + 1 < q)
    {f : (ℕ →₀ ℕ) → X} (hf : InBanachHidaDist r p f) :
    InBanachHidaDist s q (wickPow f n) :=
  wickPow_inBanachHidaDist_of_le hr hrs hn (by linarith) hf

/-- **Corollary 1.1 on `HidaDistSpace` (`q > p + 1`)**: for `n ≥ 1`, `2 ≤ r ≤ s`, and
`p + 1 < q`, `F ∈ (FS)_{-r, -p}` implies `F^◇n ∈ (FS)_{-s, -q}`. -/
theorem wickPowDist_inHidaDistHilbert {r s p q : ℝ}
    (hr : 2 ≤ r) (hrs : r ≤ s) {n : ℕ} (hn : 1 ≤ n) (hpq : p + 1 < q)
    {F : HidaDistSpace} (hF : InHidaDistHilbert r p (hidaDistCoeff F)) :
    InHidaDistHilbert s q (hidaDistCoeff (wickPowDist F n)) := by
  rw [← inBanachHidaDist_real_iff]
  have heq : hidaDistCoeff (wickPowDist F n) = wickPow (hidaDistCoeff F) n :=
    funext (hidaDistCoeff_wickPowDist F n)
  rw [heq]
  exact wickPow_inBanachHidaDist hr hrs hn hpq (inBanachHidaDist_real_iff.mpr hF)

end WickClosure

end Papers.arxiv_2303_07348
