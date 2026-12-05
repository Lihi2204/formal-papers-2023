module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Manfredini, Stefano Pagliarani,
   Sergio Polidoro, "Intrinsic H\"older spaces for fractional kinetic operators",
   arXiv:2309.16350, https://arxiv.org/abs/2309.16350, DOI:
   https://doi.org/10.1007/s00028-025-01062-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_16350.FlowTaylor

/-!
# Spatial Hölder Regularity via the Commutator Loop

The Hörmander commutator loop and six-box spatial Hölder estimate
$|u(t,x,v) - u(t,x+h,v)| \le c \|u\|_{C^\alpha} \|h\|^{\alpha / (\vartheta + 1)}$
for $\alpha \in (0, 1 + \vartheta]$ (Proposition 3.3) under standard Lean axioms.

## Source correspondence

* `ManfrediniPagliaraniPolidoro_arxiv.tex` (`arXiv:2309.16350v1`):
  - Section 3, Proposition `prop:holder_x` (`\eqref{eq:claim}`, `\eqref{eq:gamma_k1_bis}`,
    `\eqref{eq:gamma_k1_ter}`, `\eqref{eq-boxes}`): `expY_neg_expZ_neg_expY_expZ_step`,
    `holder_x_of_le_one_add_theta`.
-/

public section
noncomputable section

open Finset Filter Set KineticTransport.GalileanGroup

namespace Papers.arxiv_2309_16350

variable {d : ℕ}

/-! ### Spatial Hölder Regularity — Proposition 3.3 (`prop:holder_x`) -/

private lemma sum_inv_factorial_le_exp_one (s : Finset ℕ) :
    ∑ j ∈ s, (1 / (j.factorial : ℝ)) ≤ Real.exp 1 := by
  have hsub : s ⊆ Finset.range (s.sup id + 1) := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  calc ∑ j ∈ s, (1 / (j.factorial : ℝ))
    _ ≤ ∑ j ∈ Finset.range (s.sup id + 1), (1 / (j.factorial : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = ∑ j ∈ Finset.range (s.sup id + 1), (1 : ℝ) ^ j / (j.factorial : ℝ) := by simp
    _ ≤ Real.exp 1 := Real.sum_le_exp_of_nonneg zero_le_one _

private lemma sum_Icc1_eq_sub_zero {n : ℕ} (f : ℕ → ℝ) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ 1 ≤ j), f j =
      (∑ j ∈ Finset.range (n + 1), f j) - f 0 := by
  rw [Finset.sum_range_succ']
  have hfilt : (Finset.range (n + 1)).filter (fun j ↦ 1 ≤ j) =
      (Finset.range n).image Nat.succ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨m, hm, h2⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h), add_sub_cancel_right]

/-- Exact four-step commutator identity (`\eqref{eq:gamma_k1_bis}`–`\eqref{eq:gamma_k1_ter}`)
steering $(t, x, v)$ to $(t, x + h, v)$ via $e^{-\tau^\vartheta Y} e^{-\tau Z_w}
e^{\tau^\vartheta Y} e^{\tau Z_w}(t, x, v)$ with $w = h / \|h\|$ and
$\tau = \|h\|^{1 / (\vartheta + 1)}$. -/
theorem expY_neg_expZ_neg_expY_expZ_step {θ : ℝ} (hθ : 0 < θ)
    (z : PhaseSpace d) {h : VecSpace d} (hh : h ≠ 0) :
    let w := (1 / ‖h‖) • h
    let τ := ‖h‖ ^ (1 / (θ + 1))
    let z₂ := expZ w τ z
    let z₃ := expY (τ ^ θ) z₂
    let z₄ := expZ w (-τ) z₃
    expY (-(τ ^ θ)) z₄ = ⟨z.t, z.x + h, z.v⟩ := by
  dsimp only
  have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hτ_nonneg : 0 ≤ ‖h‖ ^ (1 / (θ + 1)) := Real.rpow_nonneg hnorm_pos.le _
  have hneg : expZ ((1 / ‖h‖) • h) (-(‖h‖ ^ (1 / (θ + 1)))) =
      expZ (-((1 / ‖h‖) • h)) (‖h‖ ^ (1 / (θ + 1))) := by
    funext p; ext <;> simp [expZ_def, neg_smul, smul_neg]
  rw [hneg, exp_commutator_loop hθ hτ_nonneg]
  ext
  · rfl
  · simp only [← Real.rpow_mul hnorm_pos.le, one_div_mul_cancel (by linarith : θ + 1 ≠ 0),
      Real.rpow_one, smul_smul, mul_one_div_cancel hnorm_pos.ne', one_smul]
  · rfl

/-- Proposition 3.3 (`\eqref{eq:claim}`): spatial Hölder bound
$|u(t, x, v) - u(t, x + h, v)| \le c \|u\|_{C^\alpha} \|h\|^{\alpha / (\vartheta + 1)}$
for $\alpha \in (0, 1 + \vartheta]$. -/
theorem holder_x_of_le_one_add_theta {θ α : ℝ} (hθ : 0 < θ) (hα0 : 0 < α)
    (hα : α ≤ 1 + θ) :
    ∃ c > 0, ∀ {u : PhaseSpace d → ℝ}, InIntrinsicHolder θ α u →
      ∀ (z : PhaseSpace d) (h : VecSpace d),
        |u z - u ⟨z.t, z.x + h, z.v⟩| ≤
          c * intrinsicHolderSeminorm θ α u * ‖h‖ ^ (α / (θ + 1)) := by
  let B : ℝ := (Real.sqrt d + 1) ^ (1 + θ)
  have hB : 1 ≤ B := Real.one_le_rpow (by linarith [Real.sqrt_nonneg d]) (by linarith)
  let c : ℝ := 2 + 2 * (1 + Real.exp 1) * B
  refine ⟨c, by positivity, fun {u} hu z h ↦ ?_⟩
  by_cases hh : h = 0
  · subst hh
    have hpt : (⟨z.t, z.x + 0, z.v⟩ : PhaseSpace d) = z := by ext <;> simp
    rw [hpt, sub_self, abs_zero, norm_zero, Real.zero_rpow (div_pos hα0 (by linarith)).ne',
      mul_zero]
  · have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    let w : VecSpace d := (1 / ‖h‖) • h
    let τ : ℝ := ‖h‖ ^ (1 / (θ + 1))
    have hτ : 0 < τ := Real.rpow_pos_of_pos hnorm_pos _
    have hw_norm : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hSw_lt : ∑ i : Fin d, |w.ofLp i| < Real.sqrt d + 1 := by
      have hsq := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
        (fun i ↦ |w.ofLp i|) (fun _ ↦ (1 : ℝ))
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sq_abs] at hsq
      rw [← EuclideanSpace.real_norm_sq_eq w, hw_norm, one_pow, Real.sqrt_one, one_mul] at hsq
      linarith
    have hSw_rpow : ∀ {β : ℝ}, 0 ≤ β → β ≤ 1 + θ → (∑ i : Fin d, |w.ofLp i|) ^ β ≤ B :=
      fun hβ0 hβ1 ↦ (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        hSw_lt.le hβ0).trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.sqrt_nonneg d]) hβ1)
    let R : ℝ := ‖h‖ ^ (α / (θ + 1))
    have hR : 0 ≤ R := Real.rpow_nonneg hnorm_pos.le _
    have hτα : τ ^ α = R := by simp only [τ, R, ← Real.rpow_mul hnorm_pos.le]; congr 1; ring
    have hτθ_rpow : ∀ {p : ℝ}, (τ ^ θ) ^ p = τ ^ (θ * p) := fun {_} ↦ by
      rw [← Real.rpow_mul hτ.le]
    let z₂ := expZ w τ z
    let z₃ := expY (τ ^ θ) z₂
    let z₄ := expZ w (-τ) z₃
    let z₅ := expY (-(τ ^ θ)) z₄
    have hz₅ : z₅ = ⟨z.t, z.x + h, z.v⟩ := expY_neg_expZ_neg_expY_expZ_step hθ z hh
    let J_Y : Finset ℕ := (Finset.range (Nat.ceil (α / θ))).filter (fun j ↦ 1 ≤ j)
    let K_Z : Finset ℕ := (Finset.range (Nat.ceil α)).filter (fun k ↦ 1 ≤ k)
    let I₁ := u z₅ - u z₄ - ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j u z₄
    let I₂ := u z₄ - u z₃ - ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k u z₃
    let I₃ := u z₃ - u z₂ + ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j u z₃
    let I₄ := u z₂ - u z + ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k u z₂
    let I₅ := ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) *
      (iterYDeriv j u z₄ - iterYDeriv j u z₃)
    let I₆ := ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) *
      (iterZDeriv w k u z₂ - iterZDeriv w k u z₃)
    have hdecomp : u ⟨z.t, z.x + h, z.v⟩ - u z = I₁ + I₂ + I₃ + I₄ + I₅ - I₆ := by
      rw [← hz₅]; dsimp only [I₁, I₂, I₃, I₄, I₅, I₆]
      have hY_comb :
          (∑ j ∈ J_Y, (-(τ ^ θ)) ^ j / (j.factorial : ℝ) *
              (iterYDeriv j u z₄ - iterYDeriv j u z₃)) -
            (∑ j ∈ J_Y, (-(τ ^ θ)) ^ j / (j.factorial : ℝ) * iterYDeriv j u z₄) +
            (∑ j ∈ J_Y, (-(τ ^ θ)) ^ j / (j.factorial : ℝ) * iterYDeriv j u z₃) = 0 := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun _ _ ↦ by ring
      have hZ_comb :
          (∑ k ∈ K_Z, (-τ) ^ k / (k.factorial : ℝ) * iterZDeriv w k u z₂) -
            (∑ k ∈ K_Z, (-τ) ^ k / (k.factorial : ℝ) * iterZDeriv w k u z₃) -
            (∑ k ∈ K_Z, (-τ) ^ k / (k.factorial : ℝ) *
              (iterZDeriv w k u z₂ - iterZDeriv w k u z₃)) = 0 := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_eq_zero fun _ _ ↦ by ring
      linarith
    let M := intrinsicHolderSeminorm θ α u
    have hM : 0 ≤ M := intrinsicHolderSeminorm_nonneg θ α u
    have hz₂_eq : z₂ = expY (-(τ ^ θ)) z₃ := by
      simp only [z₃, ← expY_add, neg_add_cancel, expY_zero]
    have hz_eq : z = expZ w (-τ) z₂ := by
      simp only [z₂, ← expZ_add, neg_add_cancel, expZ_zero]
    have hI135 : |I₁| ≤ 1 * M * R ∧ |I₃| ≤ 1 * M * R ∧ |I₅| ≤ Real.exp 1 * B * M * R := by
      by_cases hαθ : α ≤ θ
      · have hJY : J_Y = ∅ := by
          ext j; simp only [J_Y, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
            iff_false, not_and, not_le]
          intro _; have : Nat.ceil (α / θ) ≤ 1 :=
            Nat.ceil_le.mpr (by rw [Nat.cast_one, div_le_one hθ]; exact hαθ)
          omega
        obtain ⟨huY, hsemY⟩ := holder_base_of_le_theta hθ hα0 hαθ hu
        have hY_step : ∀ p, |u (expY (-(τ ^ θ)) p) - u p| ≤ 1 * M * R := fun p ↦ by
          refine (abs_expY_sub_le_yHolderSeminorm hθ hα0 huY p (-(τ ^ θ))).trans ?_
          rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ θ), hτθ_rpow,
            mul_div_cancel₀ α hθ.ne', hτα, one_mul]
          exact mul_le_mul_of_nonneg_right hsemY hR
        exact ⟨by simpa [I₁, hJY, z₅] using hY_step z₄,
          by simpa [I₃, hJY, hz₂_eq, abs_sub_comm] using hY_step z₃,
          by simp only [I₅, hJY, Finset.sum_empty, abs_zero]; positivity⟩
      · have hθα : θ < α := lt_of_not_ge hαθ
        let n := Nat.ceil (α / θ) - 1
        have hceil_ge : 2 ≤ Nat.ceil (α / θ) :=
          Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by rw [Nat.cast_one, one_lt_div hθ]; exact hθα))
        have hceil_eq : Nat.ceil (α / θ) = n + 1 := by dsimp [n]; omega
        let γY := α - θ * (n : ℝ)
        have hγY0 : 0 < γY := by
          have := (lt_div_iff₀ hθ).mp (Nat.lt_ceil.mp (by omega : n < Nat.ceil (α / θ)))
          dsimp [γY]; linarith
        have hγYθ : γY ≤ θ := by
          have := (div_le_iff₀ hθ).mp (hceil_eq ▸ Nat.le_ceil (α / θ) : α / θ ≤ ((n + 1 : ℕ) : ℝ))
          dsimp [γY]; push_cast at this; linarith
        have hαY : θ * (n : ℝ) + γY = α := by dsimp [γY]; ring
        have huY : InIntrinsicHolder θ (θ * (n : ℝ) + γY) u := hαY.symm ▸ hu
        have hJY_eq : J_Y = (Finset.range (n + 1)).filter (fun j ↦ 1 ≤ j) := by
          simp [J_Y, hceil_eq]
        have hfac1 : (1 / (n.factorial : ℝ)) ≤ 1 :=
          div_le_one_of_le₀
            (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n))
            (by positivity)
        have hrp : |-(τ ^ θ)| ^ ((n : ℝ) + γY / θ) = R := by
          rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ θ), hτθ_rpow]
          have : θ * ((n : ℝ) + γY / θ) = α := by field_simp [hθ.ne']; linarith [hαY]
          rw [this, hτα]
        have hY_tay : ∀ p, |u (expY (-(τ ^ θ)) p) - u p -
            ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j u p| ≤ 1 * M * R := by
          intro p
          have hsum : ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j u p =
              (∑ j ∈ Finset.range (n + 1),
                ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j u p) - u p := by
            rw [hJY_eq, sum_Icc1_eq_sub_zero]; simp only [pow_zero, Nat.factorial_zero,
              Nat.cast_one, div_one, one_mul, iterYDeriv_zero]
          have heq : u (expY (-(τ ^ θ)) p) - u p -
              ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j u p =
              u (expY (-(τ ^ θ)) p) - ∑ j ∈ Finset.range (n + 1),
                ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j u p := by rw [hsum]; ring
          rw [heq]; have htb := abs_sub_taylorY_le hθ hγY0 hγYθ n huY p (-(τ ^ θ))
          rw [hrp, hαY] at htb; exact htb.trans (by gcongr)
        have h3 : |I₃| ≤ 1 * M * R := by
          have : I₃ = -(u (expY (-(τ ^ θ)) z₃) - u z₃ -
              ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j u z₃) := by
            dsimp only [I₃]; rw [← hz₂_eq]; ring
          rw [this, abs_neg]; exact hY_tay z₃
        have h5 : |I₅| ≤ Real.exp 1 * B * M * R := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j ∈ J_Y, |((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) *
                (iterYDeriv j u z₄ - iterYDeriv j u z₃)|
            _ ≤ ∑ j ∈ J_Y, (1 / (j.factorial : ℝ)) * (B * M * R) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_lt : j < n + 1 := by
                have := (Finset.mem_filter.mp hj).1
                rw [hceil_eq, Finset.mem_range] at this; exact this
              have hj_ge1 : 1 ≤ j := (Finset.mem_filter.mp hj).2
              have hj_le : j ≤ n := Nat.lt_succ_iff.mp hj_lt
              have hreg_j := iterYDeriv_inIntrinsicHolder hθ hγY0 huY hj_le
              have hsem_j := iterYDeriv_seminorm_le hθ hγY0 huY hj_le
              let αj := θ * ((n - j : ℕ) : ℝ) + γY
              have hαj_eq : αj = α - θ * (j : ℝ) := by
                dsimp [αj]; rw [Nat.cast_sub hj_le]; linarith [hαY]
              have hαj0 : 0 < αj := by dsimp [αj]; positivity
              have hαj1 : αj ≤ 1 := by
                have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge1
                nlinarith [hαj_eq, hα]
              have hdiff_j := abs_sub_expZ_le_of_le_one hθ hαj0 hαj1 hreg_j z₃ w (-τ)
              rw [abs_neg, abs_of_pos hτ] at hdiff_j
              rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ θ),
                Nat.abs_cast]
              have hrpow_j : (τ ^ θ) ^ j * τ ^ αj = R := by
                rw [← Real.rpow_natCast (τ ^ θ) j, hτθ_rpow, ← Real.rpow_add hτ,
                  show θ * (j : ℝ) + αj = α by linarith [hαj_eq], hτα]
              have hsem_j' : intrinsicHolderSeminorm θ αj (iterYDeriv j u) ≤ M :=
                hsem_j.trans_eq (by rw [hαY])
              have hstep_j : (τ ^ θ) ^ j * |iterYDeriv j u z₄ - iterYDeriv j u z₃| ≤ B * M * R := by
                calc (τ ^ θ) ^ j * |iterYDeriv j u (expZ w (-τ) z₃) - iterYDeriv j u z₃|
                  _ ≤ (τ ^ θ) ^ j * ((∑ i : Fin d, |w.ofLp i|) ^ αj *
                        intrinsicHolderSeminorm θ αj (iterYDeriv j u) * τ ^ αj) :=
                    mul_le_mul_of_nonneg_left hdiff_j (by positivity)
                  _ ≤ (τ ^ θ) ^ j * ((B * M) * τ ^ αj) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                      (mul_le_mul (hSw_rpow hαj0.le (by linarith)) hsem_j'
                        (intrinsicHolderSeminorm_nonneg _ _ _) (by positivity))
                      (Real.rpow_nonneg hτ.le _)) (by positivity)
                  _ = B * M * R := by rw [← hrpow_j]; ring
              calc ((τ ^ θ) ^ j / (j.factorial : ℝ)) *
                    |iterYDeriv j u z₄ - iterYDeriv j u z₃|
                _ = (1 / (j.factorial : ℝ)) *
                      ((τ ^ θ) ^ j * |iterYDeriv j u z₄ - iterYDeriv j u z₃|) := by ring
                _ ≤ (1 / (j.factorial : ℝ)) * (B * M * R) :=
                  mul_le_mul_of_nonneg_left hstep_j (by positivity)
            _ ≤ Real.exp 1 * B * M * R := by
              rw [← Finset.sum_mul]
              exact (mul_le_mul_of_nonneg_right
                (sum_inv_factorial_le_exp_one J_Y) (by positivity)).trans_eq (by ring)
        exact ⟨hY_tay z₄, h3, h5⟩
    have hI246 : |I₂| ≤ B * M * R ∧ |I₄| ≤ B * M * R ∧ |I₆| ≤ Real.exp 1 * B * M * R := by
      by_cases hα1 : α ≤ 1
      · have hKZ : K_Z = ∅ := by
          ext k; simp only [K_Z, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
            iff_false, not_and, not_le]
          intro _; have : Nat.ceil α ≤ 1 := Nat.ceil_le.mpr (by simpa using hα1); omega
        have hZ_step : ∀ p, |u (expZ w (-τ) p) - u p| ≤ B * M * R := fun p ↦ by
          have hbd := abs_sub_expZ_le_of_le_one hθ hα0 hα1 hu p w (-τ)
          rw [abs_neg, abs_of_pos hτ, hτα] at hbd
          exact hbd.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hSw_rpow hα0.le hα) hM) hR)
        exact ⟨by simpa [I₂, hKZ, z₄] using hZ_step z₃,
          by simpa [I₄, hKZ, hz_eq, abs_sub_comm] using hZ_step z₂,
          by simp only [I₆, hKZ, Finset.sum_empty, abs_zero]; positivity⟩
      · have h1α : 1 < α := lt_of_not_ge hα1
        let m := Nat.ceil α - 1
        have hceil_ge : 2 ≤ Nat.ceil α :=
          Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by exact_mod_cast h1α))
        have hceil_eq : Nat.ceil α = m + 1 := by dsimp [m]; omega
        let γZ := α - (m : ℝ)
        have hγZ0 : 0 < γZ := by
          have := Nat.lt_ceil.mp (by omega : m < Nat.ceil α); dsimp [γZ]; linarith
        have hγZ1 : γZ ≤ 1 := by
          have hle := hceil_eq ▸ Nat.le_ceil α; dsimp [γZ]; push_cast at hle; linarith
        have hαZ : (m : ℝ) + γZ = α := by dsimp [γZ]; ring
        have huZ : InIntrinsicHolder θ ((m : ℝ) + γZ) u := hαZ.symm ▸ hu
        have hKZ_eq : K_Z = (Finset.range (m + 1)).filter (fun k ↦ 1 ≤ k) := by
          simp [K_Z, hceil_eq]
        have hfac_le : (∑ i : Fin d, |w.ofLp i|) ^ α / (m.factorial : ℝ) ≤ B :=
          (div_le_div₀ (by positivity) (hSw_rpow hα0.le hα) zero_lt_one
            (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m))).trans_eq
            (div_one B)
        have hZ_tay : ∀ p, |u (expZ w (-τ) p) - u p -
            ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k u p| ≤ B * M * R := by
          intro p
          have hsum : ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k u p =
              (∑ k ∈ Finset.range (m + 1),
                ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k u p) - u p := by
            rw [hKZ_eq, sum_Icc1_eq_sub_zero]; simp only [pow_zero, Nat.factorial_zero,
              Nat.cast_one, div_one, one_mul, iterZDeriv_zero]
          have heq : u (expZ w (-τ) p) - u p -
              ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k u p =
              u (expZ w (-τ) p) - ∑ k ∈ Finset.range (m + 1),
                ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k u p := by rw [hsum]; ring
          rw [heq]; have htb := abs_sub_taylorZDir_le hθ hγZ0 hγZ1 m huZ p w (-τ)
          rw [abs_neg, abs_of_pos hτ, hαZ, hτα] at htb; exact htb.trans (by gcongr)
        have h4 : |I₄| ≤ B * M * R := by
          have : I₄ = -(u (expZ w (-τ) z₂) - u z₂ -
              ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k u z₂) := by
            dsimp only [I₄]; rw [← hz_eq]; ring
          rw [this, abs_neg]; exact hZ_tay z₂
        have h6 : |I₆| ≤ Real.exp 1 * B * M * R := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ k ∈ K_Z, |((-τ) ^ k / (k.factorial : ℝ)) *
                (iterZDeriv w k u z₂ - iterZDeriv w k u z₃)|
            _ ≤ ∑ k ∈ K_Z, (1 / (k.factorial : ℝ)) * (B * M * R) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_lt : k < m + 1 := by
                have := (Finset.mem_filter.mp hk).1
                rw [hceil_eq, Finset.mem_range] at this; exact this
              have hk_ge1 : 1 ≤ k := (Finset.mem_filter.mp hk).2
              have hk_le : k ≤ m := Nat.lt_succ_iff.mp hk_lt
              have hreg_k := iterZDeriv_inIntrinsicHolder hθ hγZ0 huZ w hk_le
              have hsem_k := iterZDeriv_seminorm_le hθ hγZ0 huZ w hk_le
              let αk := ((m - k : ℕ) : ℝ) + γZ
              have hαk_eq : αk = α - (k : ℝ) := by
                dsimp [αk]; rw [Nat.cast_sub hk_le]; linarith [hαZ]
              have hαk0 : 0 < αk := by dsimp [αk]; positivity
              have hαkθ : αk ≤ θ := by
                have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
                linarith [hαk_eq, hα]
              obtain ⟨hyY_k, hsemY_k⟩ := holder_base_of_le_theta hθ hαk0 hαkθ hreg_k
              have hdiff_k := abs_expY_sub_le_yHolderSeminorm hθ hαk0 hyY_k z₂ (τ ^ θ)
              rw [abs_of_pos (Real.rpow_pos_of_pos hτ θ), hτθ_rpow,
                mul_div_cancel₀ αk hθ.ne'] at hdiff_k
              rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos hτ, Nat.abs_cast]
              have hrpow_k : τ ^ k * τ ^ αk = R := by
                rw [← Real.rpow_natCast τ k, ← Real.rpow_add hτ,
                  show (k : ℝ) + αk = α by linarith [hαk_eq], hτα]
              have hSw_k : (∑ i : Fin d, |w.ofLp i|) ^ k ≤ B := by
                rw [← Real.rpow_natCast]
                exact hSw_rpow (Nat.cast_nonneg k) (by linarith [hαk0, hαk_eq])
              have hsem_k' : yHolderSeminorm θ αk (iterZDeriv w k u) ≤ B * M := by
                calc yHolderSeminorm θ αk (iterZDeriv w k u)
                  _ ≤ intrinsicHolderSeminorm θ αk (iterZDeriv w k u) := hsemY_k
                  _ ≤ (∑ i : Fin d, |w.ofLp i|) ^ k *
                        intrinsicHolderSeminorm θ ((m : ℝ) + γZ) u := hsem_k
                  _ ≤ B * M :=
                    mul_le_mul hSw_k (by rw [hαZ]) (by rw [hαZ]; exact hM) (by positivity)
              have hstep_k : τ ^ k * |iterZDeriv w k u z₂ - iterZDeriv w k u z₃| ≤ B * M * R := by
                calc τ ^ k * |iterZDeriv w k u z₂ - iterZDeriv w k u z₃|
                  _ = τ ^ k * |iterZDeriv w k u (expY (τ ^ θ) z₂) - iterZDeriv w k u z₂| := by
                    rw [abs_sub_comm]
                  _ ≤ τ ^ k * (yHolderSeminorm θ αk (iterZDeriv w k u) * τ ^ αk) :=
                    mul_le_mul_of_nonneg_left hdiff_k (by positivity)
                  _ ≤ τ ^ k * ((B * M) * τ ^ αk) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hsem_k' (Real.rpow_nonneg hτ.le _))
                      (by positivity)
                  _ = B * M * R := by rw [← hrpow_k]; ring
              calc (τ ^ k / (k.factorial : ℝ)) *
                    |iterZDeriv w k u z₂ - iterZDeriv w k u z₃|
                _ = (1 / (k.factorial : ℝ)) *
                      (τ ^ k * |iterZDeriv w k u z₂ - iterZDeriv w k u z₃|) := by ring
                _ ≤ (1 / (k.factorial : ℝ)) * (B * M * R) :=
                  mul_le_mul_of_nonneg_left hstep_k (by positivity)
            _ ≤ Real.exp 1 * B * M * R := by
              rw [← Finset.sum_mul]
              exact (mul_le_mul_of_nonneg_right
                (sum_inv_factorial_le_exp_one K_Z) (by positivity)).trans_eq (by ring)
        exact ⟨hZ_tay z₃, h4, h6⟩
    rw [abs_sub_comm, hdecomp]
    calc |I₁ + I₂ + I₃ + I₄ + I₅ - I₆|
      _ ≤ |I₁ + I₂ + I₃ + I₄ + I₅| + |I₆| := abs_sub _ _
      _ ≤ |I₁ + I₂ + I₃ + I₄| + |I₅| + |I₆| := by linarith [abs_add_le (I₁ + I₂ + I₃ + I₄) I₅]
      _ ≤ |I₁ + I₂ + I₃| + |I₄| + |I₅| + |I₆| := by linarith [abs_add_le (I₁ + I₂ + I₃) I₄]
      _ ≤ |I₁ + I₂| + |I₃| + |I₄| + |I₅| + |I₆| := by linarith [abs_add_le (I₁ + I₂) I₃]
      _ ≤ |I₁| + |I₂| + |I₃| + |I₄| + |I₅| + |I₆| := by linarith [abs_add_le I₁ I₂]
      _ ≤ 1 * M * R + B * M * R + 1 * M * R + B * M * R +
            Real.exp 1 * B * M * R + Real.exp 1 * B * M * R := by
        linarith [hI135.1, hI135.2.1, hI135.2.2, hI246.1, hI246.2.1, hI246.2.2]
      _ = c * M * R := by dsimp [c]; ring

end Papers.arxiv_2309_16350
