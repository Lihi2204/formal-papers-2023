module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemant Masal, Subhash Kendre, Hemant Bhate,
   "Theta function identities and q series", arXiv:2312.05844, https://arxiv.org/abs/2312.05844.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05844.ThetaDefs

/-!
# Classical Theta Identities and Landen Transformations

This module establishes the classical product identities, second- and fourth-order Jacobi theta
identities, the classical null identity, classical Landen transformations, and higher-order
Landen transformations (for $n = 3$, $n = 4$, and all even $n \ge 2$) on the upper half-plane
$\mathrm{Im}\,\tau > 0$.

## Main declarations

- `theta_mul_thetaChar_zero_half`, `thetaChar_zero_half_zero_mul_theta`,
  `theta_mul_thetaChar_zero_third`, `theta_mul_thetaChar_zero_neg_third`,
  `theta_mul_thetaChar_third_zero`: product identities for classical theta functions with
  characteristics.
- `theta_sq_sub_thetaChar_half_zero_sq`, `classical_second_order`: second-order Jacobi theta
  identities.
- `classical_fourth_order_one`, `classical_fourth_order_two`, `classical_null_identity`:
  fourth-order Jacobi theta identities and the classical null identity.
- `landen_classical_odd`, `landen_classical_sq`: classical doubling Landen identities.
- `landen_n3`, `landen_n4`, `landen_even`: higher-order Landen transformations for $n = 3$,
  $n = 4$, and every even $n \ge 2$.

## Source correspondence

- `JRMS.tex`:
  - Section 4 (lines 268–281): product identities (`theta_mul_thetaChar_zero_half` through
    `theta_mul_thetaChar_third_zero`).
  - Section 4 (lines 284–379): classical second-order, fourth-order, and null identities
    (`classical_null_identity`, `theta_sq_sub_thetaChar_half_zero_sq`, `classical_second_order`,
    `classical_fourth_order_one`, `classical_fourth_order_two`).
  - Section 4 (lines 380–387): classical Landen identities (`landen_classical_odd`,
    `landen_classical_sq`).
  - Section 4 (lines 389–468): $n = 3$, $n = 4$, and even-$n$ Landen transformations
    (`landen_n3`, `landen_n4`, `landen_even`).

Three discrepancies in Section 4 of `JRMS.tex` are repaired in the statements formalized here:
(1) in lines 296, 351, 365, and 373, the second fourth-order identity ends with
$\theta_{0, 1/2}^2(0, \tau)$ in place of $\theta^2(0, \tau)$, and `classical_fourth_order_two`
proves the corrected identity with $\theta^2(0, \tau)$; (2) in line 383, the first classical Landen
identity writes $\theta_{1/2, 1/2}(0, \tau)$ (which vanishes identically) in the numerator in place
of $\theta_{1/2, 1/2}(x, \tau)$, and `landen_classical_odd` proves the corrected identity with
$\theta_{1/2, 1/2}(x, \tau)$; and (3) in lines 458–464, the even-$n$ Landen remark writes
$\theta_{1/2, 0}(x, \tau)\theta_{1/2, 0}(0, \tau)$ on the right-hand side instead of
$\theta_{0, 1/2}(x, \tau)\theta_{0, 1/2}(0, \tau)$ and restricts to $n \ge 6$, while `landen_even`
proves the corrected identity for all even $n \ge 2$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2312_05844

open Complex

/-! ### Lattice-Splitting Equivalences -/

private def parityGridEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | .inl (p, q) => (p + q, p - q)
    | .inr (p, q) => (p + q + 1, p - q)
  invFun mn :=
    let p := (mn.1 + mn.2) / 2
    let q := p - mn.2
    if (mn.1 + mn.2) % 2 = 0 then .inl (p, q) else .inr (p, q)
  left_inv s := by
    rcases s with ⟨p, q⟩ | ⟨p, q⟩
    · dsimp only
      split_ifs with h
      · congr 1
        ext <;> dsimp <;> omega
      · exfalso
        omega
    · dsimp only
      split_ifs with h
      · exfalso
        omega
      · congr 1
        ext <;> dsimp <;> omega
  right_inv mn := by
    rcases mn with ⟨m, n⟩
    dsimp only
    split_ifs with h
    · ext <;> dsimp <;> omega
    · ext <;> dsimp <;> omega

private lemma thetaChar_mul_thetaChar_eq_sum_of_parity
    {a₁ b₁ x₁ a₂ b₂ x₂ α₁ β₁ y₁ γ₁ δ₁ z₁ α₂ β₂ y₂ γ₂ δ₂ z₂ : ℂ}
    {τ : ℂ} (hτ : 0 < τ.im)
    (hEven : ∀ p q : ℤ,
      genThetaCharTerm a₁ b₁ x₁ τ 1 (p + q) * genThetaCharTerm a₂ b₂ x₂ τ 1 (p - q) =
        genThetaCharTerm α₁ β₁ y₁ (2 * τ) 1 p * genThetaCharTerm γ₁ δ₁ z₁ (2 * τ) 1 q)
    (hOdd : ∀ p q : ℤ,
      genThetaCharTerm a₁ b₁ x₁ τ 1 (p + q + 1) * genThetaCharTerm a₂ b₂ x₂ τ 1 (p - q) =
        genThetaCharTerm α₂ β₂ y₂ (2 * τ) 1 p * genThetaCharTerm γ₂ δ₂ z₂ (2 * τ) 1 q) :
    thetaChar a₁ b₁ x₁ τ * thetaChar a₂ b₂ x₂ τ =
      thetaChar α₁ β₁ y₁ (2 * τ) * thetaChar γ₁ δ₁ z₁ (2 * τ) +
        thetaChar α₂ β₂ y₂ (2 * τ) * thetaChar γ₂ δ₂ z₂ (2 * τ) := by
  have hτ2 : 0 < (2 * τ).im := by
    simpa [Complex.mul_im] using mul_pos zero_lt_two hτ
  have h1 : Summable fun m : ℤ ↦ ‖genThetaCharTerm a₁ b₁ x₁ τ 1 m‖ :=
    summable_norm_genThetaCharTerm a₁ b₁ x₁ hτ le_rfl
  have h2 : Summable fun n : ℤ ↦ ‖genThetaCharTerm a₂ b₂ x₂ τ 1 n‖ :=
    summable_norm_genThetaCharTerm a₂ b₂ x₂ hτ le_rfl
  let F : ℤ × ℤ → ℂ := fun mn ↦
    genThetaCharTerm a₁ b₁ x₁ τ 1 mn.1 * genThetaCharTerm a₂ b₂ x₂ τ 1 mn.2
  have hF : Summable F := summable_mul_of_summable_norm h1 h2
  have hFp : Summable (F ∘ parityGridEquiv) :=
    parityGridEquiv.summable_iff.mpr hF
  have hFinl : Summable (F ∘ parityGridEquiv ∘ Sum.inl) :=
    hFp.comp_injective Sum.inl_injective
  have hFinr : Summable (F ∘ parityGridEquiv ∘ Sum.inr) :=
    hFp.comp_injective Sum.inr_injective
  have hprod :
      thetaChar a₁ b₁ x₁ τ * thetaChar a₂ b₂ x₂ τ = ∑' mn : ℤ × ℤ, F mn := by
    rw [thetaChar_eq_tsum, thetaChar_eq_tsum]
    exact tsum_mul_tsum_of_summable_norm h1 h2
  rw [hprod, ← parityGridEquiv.tsum_eq F, hFinl.tsum_sum hFinr]
  have hE :
      (∑' pq : ℤ × ℤ, F (parityGridEquiv (.inl pq))) =
        thetaChar α₁ β₁ y₁ (2 * τ) * thetaChar γ₁ δ₁ z₁ (2 * τ) := by
    have hE_congr :
        (∑' pq : ℤ × ℤ, F (parityGridEquiv (.inl pq))) =
          ∑' pq : ℤ × ℤ,
            genThetaCharTerm α₁ β₁ y₁ (2 * τ) 1 pq.1 *
              genThetaCharTerm γ₁ δ₁ z₁ (2 * τ) 1 pq.2 := by
      refine tsum_congr fun ⟨p, q⟩ ↦ ?_
      exact hEven p q
    rw [hE_congr, thetaChar_eq_tsum, thetaChar_eq_tsum]
    exact (tsum_mul_tsum_of_summable_norm
      (summable_norm_genThetaCharTerm α₁ β₁ y₁ hτ2 le_rfl)
      (summable_norm_genThetaCharTerm γ₁ δ₁ z₁ hτ2 le_rfl)).symm
  have hO :
      (∑' pq : ℤ × ℤ, F (parityGridEquiv (.inr pq))) =
        thetaChar α₂ β₂ y₂ (2 * τ) * thetaChar γ₂ δ₂ z₂ (2 * τ) := by
    have hO_congr :
        (∑' pq : ℤ × ℤ, F (parityGridEquiv (.inr pq))) =
          ∑' pq : ℤ × ℤ,
            genThetaCharTerm α₂ β₂ y₂ (2 * τ) 1 pq.1 *
              genThetaCharTerm γ₂ δ₂ z₂ (2 * τ) 1 pq.2 := by
      refine tsum_congr fun ⟨p, q⟩ ↦ ?_
      exact hOdd p q
    rw [hO_congr, thetaChar_eq_tsum, thetaChar_eq_tsum]
    exact (tsum_mul_tsum_of_summable_norm
      (summable_norm_genThetaCharTerm α₂ β₂ y₂ hτ2 le_rfl)
      (summable_norm_genThetaCharTerm γ₂ δ₂ z₂ hτ2 le_rfl)).symm
  rw [hE, hO]

private def modGridEquiv (k : ℕ) (hk : 0 < k) : Fin k × ℤ ≃ ℤ where
  toFun rq := (rq.1 : ℤ) + (k : ℤ) * rq.2
  invFun m :=
    (⟨(m % (k : ℤ)).toNat, by
      have hkpos : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk
      have h0 : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m hkpos.ne'
      have hlt : m % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos m hkpos
      exact (Int.toNat_lt h0).mpr (by exact_mod_cast hlt)⟩, m / (k : ℤ))
  left_inv rq := by
    rcases rq with ⟨r, q⟩
    have hkpos : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := Int.natCast_nonneg r
    have hrlt : (r : ℤ) < (k : ℤ) := Int.ofNat_lt.mpr r.isLt
    have hmod : ((r : ℤ) + (k : ℤ) * q) % (k : ℤ) = (r : ℤ) := by
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr0 hrlt]
    have hdiv : ((r : ℤ) + (k : ℤ) * q) / (k : ℤ) = q := by
      rw [Int.add_mul_ediv_left (r : ℤ) q hkpos.ne', Int.ediv_eq_zero_of_lt hr0 hrlt, zero_add]
    ext
    · simp only [hmod]
      exact Int.toNat_natCast r
    · exact hdiv
  right_inv m := by
    have hkpos : (0 : ℤ) < (k : ℤ) := Int.natCast_pos.mpr hk
    have h0 : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m hkpos.ne'
    dsimp only
    rw [Int.toNat_of_nonneg h0, Int.emod_add_mul_ediv]

private lemma thetaChar_eq_sum_mod (k : ℕ) (hk : 0 < k) (a b x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaChar a b x τ =
      ∑ r ∈ Finset.range k,
        thetaChar (((r : ℂ) + a) / k) (k * b) (k * x) ((k : ℂ) ^ 2 * τ) := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hsum : Summable fun m : ℤ ↦ genThetaCharTerm a b x τ 1 m :=
    summable_thetaCharTerm a b x hτ
  have hgrid : Summable fun rq : Fin k × ℤ ↦ genThetaCharTerm a b x τ 1 (modGridEquiv k hk rq) :=
    (modGridEquiv k hk).summable_iff.mpr hsum
  rw [thetaChar_eq_tsum, ← (modGridEquiv k hk).tsum_eq, hgrid.tsum_prod, tsum_fintype]
  conv_rhs =>
    rw [← Fin.sum_univ_eq_sum_range (fun r ↦
      thetaChar (((r : ℂ) + a) / k) (k * b) (k * x) ((k : ℂ) ^ 2 * τ))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [thetaChar_eq_tsum]
  refine tsum_congr fun q ↦ ?_
  simp only [modGridEquiv, Equiv.coe_fn_mk, genThetaCharTerm_def, mul_one, pow_two]
  congr 1
  push_cast
  field_simp [hk0]
  ring

/-! ### Product Identities -/

/-- Product of `theta x τ` and `thetaChar 0 (1/2) x τ`. -/
theorem theta_mul_thetaChar_zero_half (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta x τ * thetaChar 0 (1 / 2) x τ =
      thetaChar 0 (1 / 2) (2 * x) (2 * τ) * thetaChar 0 (1 / 2) 0 (2 * τ) := by
  rw [theta_def]
  have hsplit :=
    thetaChar_mul_thetaChar_eq_sum_of_parity
      (a₁ := 0) (b₁ := 0) (x₁ := x) (a₂ := 0) (b₂ := 1 / 2) (x₂ := x)
      (α₁ := 0) (β₁ := 1 / 2) (y₁ := 2 * x) (γ₁ := 0) (δ₁ := 1 / 2) (z₁ := 0)
      (α₂ := 1 / 2) (β₂ := 1 / 2) (y₂ := 2 * x) (γ₂ := 1 / 2) (δ₂ := -1 / 2) (z₂ := 0) hτ
      (fun p q ↦ by
        simp only [genThetaCharTerm_def, mul_one, ← Complex.exp_add]
        have hexp :
            Real.pi * Complex.I * τ * ((p + q : ℤ) + (0 : ℂ)) ^ 2 +
                2 * Real.pi * Complex.I * ((p + q : ℤ) + 0) * (x + 0) +
                (Real.pi * Complex.I * τ * ((p - q : ℤ) + 0) ^ 2 +
                  2 * Real.pi * Complex.I * ((p - q : ℤ) + 0) * (x + 1 / 2)) =
              Real.pi * Complex.I * (2 * τ) * ((p : ℂ) + 0) ^ 2 +
                  2 * Real.pi * Complex.I * ((p : ℂ) + 0) * (2 * x + 1 / 2) +
                  (Real.pi * Complex.I * (2 * τ) * ((q : ℂ) + 0) ^ 2 +
                    2 * Real.pi * Complex.I * ((q : ℂ) + 0) * (0 + 1 / 2)) +
                ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          ring
        rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])
      (fun p q ↦ by
        simp only [genThetaCharTerm_def, mul_one, ← Complex.exp_add]
        congr 1
        push_cast
        ring)
  rw [hsplit, thetaChar_half_sub_half_eq_neg, thetaChar_half_half_zero, neg_zero, mul_zero,
    add_zero]

/-- Product of `thetaChar 0 (1/2) 0 τ` and `theta x τ`. -/
theorem thetaChar_zero_half_zero_mul_theta (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaChar 0 (1 / 2) 0 τ * theta x τ =
      thetaChar 0 (1 / 2) x (2 * τ) ^ 2 - thetaChar (1 / 2) (1 / 2) x (2 * τ) ^ 2 := by
  rw [theta_def]
  have hsplit :=
    thetaChar_mul_thetaChar_eq_sum_of_parity
      (a₁ := 0) (b₁ := 1 / 2) (x₁ := 0) (a₂ := 0) (b₂ := 0) (x₂ := x)
      (α₁ := 0) (β₁ := 1 / 2) (y₁ := x) (γ₁ := 0) (δ₁ := 1 / 2) (z₁ := -x)
      (α₂ := 1 / 2) (β₂ := 1 / 2) (y₂ := x) (γ₂ := 1 / 2) (δ₂ := 1 / 2) (z₂ := -x) hτ
      (fun p q ↦ by
        simp only [genThetaCharTerm_def, mul_one, ← Complex.exp_add]
        congr 1
        push_cast
        ring)
      (fun p q ↦ by
        simp only [genThetaCharTerm_def, mul_one, ← Complex.exp_add]
        congr 1
        push_cast
        ring)
  rw [hsplit, thetaChar_zero_half_neg, thetaChar_half_half_neg]
  ring

/-- Product of `theta x τ` and `thetaChar 0 (1/3) x τ`. -/
theorem theta_mul_thetaChar_zero_third (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta x τ * thetaChar 0 (1 / 3) x τ =
      thetaChar 0 (1 / 3) (2 * x) (2 * τ) * thetaChar 0 (-1 / 3) 0 (2 * τ) +
        thetaChar (1 / 2) (1 / 3) (2 * x) (2 * τ) * thetaChar (1 / 2) (-1 / 3) 0 (2 * τ) := by
  rw [theta_def]
  exact thetaChar_mul_thetaChar_eq_sum_of_parity
    (a₁ := 0) (b₁ := 0) (x₁ := x) (a₂ := 0) (b₂ := 1 / 3) (x₂ := x)
    (α₁ := 0) (β₁ := 1 / 3) (y₁ := 2 * x) (γ₁ := 0) (δ₁ := -1 / 3) (z₁ := 0)
    (α₂ := 1 / 2) (β₂ := 1 / 3) (y₂ := 2 * x) (γ₂ := 1 / 2) (δ₂ := -1 / 3) (z₂ := 0) hτ
    (fun p q ↦ by
      simp only [genThetaCharTerm_def, mul_one, ← Complex.exp_add]
      congr 1
      push_cast
      ring)
    (fun p q ↦ by
      simp only [genThetaCharTerm_def, mul_one, ← Complex.exp_add]
      congr 1
      push_cast
      ring)

/-- Product of `theta x τ` and `thetaChar 0 (-1/3) x τ`. -/
theorem theta_mul_thetaChar_zero_neg_third (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta x τ * thetaChar 0 (-1 / 3) x τ =
      thetaChar 0 (-1 / 3) (2 * x) (2 * τ) * thetaChar 0 (1 / 3) 0 (2 * τ) +
        thetaChar (1 / 2) (-1 / 3) (2 * x) (2 * τ) * thetaChar (1 / 2) (1 / 3) 0 (2 * τ) := by
  rw [theta_def]
  exact thetaChar_mul_thetaChar_eq_sum_of_parity
    (a₁ := 0) (b₁ := 0) (x₁ := x) (a₂ := 0) (b₂ := -1 / 3) (x₂ := x)
    (α₁ := 0) (β₁ := -1 / 3) (y₁ := 2 * x) (γ₁ := 0) (δ₁ := 1 / 3) (z₁ := 0)
    (α₂ := 1 / 2) (β₂ := -1 / 3) (y₂ := 2 * x) (γ₂ := 1 / 2) (δ₂ := 1 / 3) (z₂ := 0) hτ
    (fun p q ↦ by
      simp only [genThetaCharTerm_def, mul_one, ← Complex.exp_add]
      congr 1
      push_cast
      ring)
    (fun p q ↦ by
      simp only [genThetaCharTerm_def, mul_one, ← Complex.exp_add]
      congr 1
      push_cast
      ring)

/-- Product of `theta x τ` and `thetaChar (1/3) 0 x τ`. -/
theorem theta_mul_thetaChar_third_zero (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta x τ * thetaChar (1 / 3) 0 x τ =
      thetaChar (1 / 6) 0 (2 * x) (2 * τ) * thetaChar (-1 / 6) 0 0 (2 * τ) +
        thetaChar (2 / 3) 0 (2 * x) (2 * τ) * thetaChar (1 / 3) 0 0 (2 * τ) := by
  rw [theta_def]
  exact thetaChar_mul_thetaChar_eq_sum_of_parity
    (a₁ := 0) (b₁ := 0) (x₁ := x) (a₂ := 1 / 3) (b₂ := 0) (x₂ := x)
    (α₁ := 1 / 6) (β₁ := 0) (y₁ := 2 * x) (γ₁ := -1 / 6) (δ₁ := 0) (z₁ := 0)
    (α₂ := 2 / 3) (β₂ := 0) (y₂ := 2 * x) (γ₂ := 1 / 3) (δ₂ := 0) (z₂ := 0) hτ
    (fun p q ↦ by
      simp only [genThetaCharTerm_def, mul_one, ← Complex.exp_add]
      congr 1
      push_cast
      ring)
    (fun p q ↦ by
      simp only [genThetaCharTerm_def, mul_one, ← Complex.exp_add]
      congr 1
      push_cast
      ring)

private lemma theta_mul_thetaChar_neg_third_zero (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta x τ * thetaChar (-1 / 3) 0 x τ =
      thetaChar (-1 / 6) 0 (2 * x) (2 * τ) * thetaChar (1 / 6) 0 0 (2 * τ) +
        thetaChar (1 / 3) 0 (2 * x) (2 * τ) * thetaChar (2 / 3) 0 0 (2 * τ) := by
  have h := theta_mul_thetaChar_third_zero (-x) hτ
  have h0 : theta (-x) τ = theta x τ := theta_neg x τ
  have h1 : thetaChar (1 / 3) 0 (-x) τ = thetaChar (-1 / 3) 0 x τ := by
    have hp := thetaChar_neg_params (1 / 3) 0 (-x) τ
    rw [neg_zero, neg_neg, show -(1 / 3 : ℂ) = -1 / 3 by ring] at hp
    exact hp.symm
  have h2 : thetaChar (1 / 6) 0 (2 * -x) (2 * τ) = thetaChar (-1 / 6) 0 (2 * x) (2 * τ) := by
    have hp := thetaChar_neg_params (1 / 6) 0 (-(2 * x)) (2 * τ)
    rw [neg_zero, neg_neg, show -(1 / 6 : ℂ) = -1 / 6 by ring] at hp
    rw [show 2 * -x = -(2 * x) by ring]
    exact hp.symm
  have h3 : thetaChar (-1 / 6) 0 0 (2 * τ) = thetaChar (1 / 6) 0 0 (2 * τ) := by
    have hp := thetaChar_neg_params (1 / 6) 0 0 (2 * τ)
    rw [neg_zero, show -(1 / 6 : ℂ) = -1 / 6 by ring] at hp
    exact hp
  have h4 : thetaChar (2 / 3) 0 (2 * -x) (2 * τ) = thetaChar (1 / 3) 0 (2 * x) (2 * τ) := by
    have hp := thetaChar_neg_params (2 / 3) 0 (-(2 * x)) (2 * τ)
    rw [neg_zero, neg_neg, show -(2 / 3 : ℂ) = -2 / 3 by ring] at hp
    have hshift := thetaChar_int_add_left 1 (-2 / 3) 0 (2 * x) (2 * τ)
    rw [show (-2 / 3 : ℂ) + ((1 : ℤ) : ℂ) = 1 / 3 by norm_num] at hshift
    rw [show 2 * -x = -(2 * x) by ring]
    exact hp.symm.trans hshift.symm
  have h5 : thetaChar (1 / 3) 0 0 (2 * τ) = thetaChar (2 / 3) 0 0 (2 * τ) := by
    have hp := thetaChar_neg_params (1 / 3) 0 0 (2 * τ)
    rw [neg_zero, show -(1 / 3 : ℂ) = -1 / 3 by ring] at hp
    have hshift := thetaChar_int_add_left 1 (-1 / 3) 0 0 (2 * τ)
    rw [show (-1 / 3 : ℂ) + ((1 : ℤ) : ℂ) = 2 / 3 by norm_num] at hshift
    exact hp.symm.trans hshift.symm
  rw [h0, h1, h2, h3, h4, h5] at h
  exact h

/-! ### Classical Second-Order, Fourth-Order, and Null Identities -/

/-- Second-order relation from splitting `theta (x/2) (τ/4)` and `thetaChar 0 (1/2) (x/2) (τ/4)`
by parity. -/
theorem theta_sq_sub_thetaChar_half_zero_sq (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta x τ ^ 2 - thetaChar (1 / 2) 0 x τ ^ 2 =
      theta (x / 2) (τ / 4) * thetaChar 0 (1 / 2) (x / 2) (τ / 4) := by
  have hτ4 : 0 < (τ / 4).im := by
    simpa [Complex.div_ofReal_im] using div_pos hτ (by norm_num : (0 : ℝ) < 4)
  have hsum1 : theta (x / 2) (τ / 4) = theta x τ + thetaChar (1 / 2) 0 x τ := by
    rw [theta_def, thetaChar_eq_sum_mod 2 (by decide) 0 0 (x / 2) hτ4]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Nat.cast_zero, add_zero, zero_div, Nat.cast_ofNat, mul_zero, Nat.cast_one]
    rw [show (2 : ℂ) * (x / 2) = x by ring, show (2 : ℂ) ^ 2 * (τ / 4) = τ by ring, ← theta_def]
  have hsum2 : thetaChar 0 (1 / 2) (x / 2) (τ / 4) = theta x τ - thetaChar (1 / 2) 0 x τ := by
    rw [thetaChar_eq_sum_mod 2 (by decide) 0 (1 / 2) (x / 2) hτ4]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [Nat.cast_zero, add_zero, zero_div, Nat.cast_ofNat, Nat.cast_one]
    rw [show (2 : ℂ) * (x / 2) = x by ring, show (2 : ℂ) ^ 2 * (τ / 4) = τ by ring,
      show (2 : ℂ) * (1 / 2 : ℂ) = 0 + 1 by norm_num,
      thetaChar_add_one_right, thetaChar_add_one_right, mul_zero, Complex.exp_zero, one_mul,
      show (2 : ℂ) * Real.pi * Complex.I * (1 / 2 : ℂ) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I, neg_one_mul, ← theta_def, sub_eq_add_neg]
  rw [hsum1, hsum2]
  ring

/-- Classical second-order theta identity relating `2 * τ` and `τ`. -/
theorem classical_second_order (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta x (2 * τ) ^ 2 - thetaChar (1 / 2) 0 x (2 * τ) ^ 2 =
      thetaChar 0 (1 / 2) x τ * thetaChar 0 (1 / 2) 0 τ := by
  have hτ2 : 0 < (2 * τ).im := by
    simpa [Complex.mul_im] using mul_pos zero_lt_two hτ
  have h := theta_sq_sub_thetaChar_half_zero_sq x hτ2
  rw [show 2 * τ / 4 = τ / 2 by ring] at h
  have hp := theta_mul_thetaChar_zero_half (x / 2) (τ := τ / 2) (by
    simpa [Complex.div_ofReal_im] using half_pos hτ)
  rw [show 2 * (x / 2) = x by ring, show 2 * (τ / 2) = τ by ring] at hp
  exact h.trans hp

private lemma classical_second_order_add (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta x (2 * τ) ^ 2 + thetaChar (1 / 2) 0 x (2 * τ) ^ 2 =
      theta x τ * theta 0 τ := by
  have hτ1 : 0 < (τ + 1).im := by simpa using hτ
  have h := classical_second_order x hτ1
  rw [theta_add_one_tau_double, thetaChar_half_zero_add_one_tau_double,
    thetaChar_zero_half_add_one_tau, thetaChar_zero_half_add_one_tau] at h
  rw [mul_pow, Complex.I_sq, neg_one_mul, sub_neg_eq_add] at h
  exact h

private lemma half_tau_sq_relations (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    let a := theta 0 (τ / 2)
    let ax := theta x (τ / 2)
    let b := thetaChar 0 (1 / 2) 0 (τ / 2)
    let bx := thetaChar 0 (1 / 2) x (τ / 2)
    2 * theta x τ ^ 2 = ax * a + bx * b ∧
      2 * thetaChar (1 / 2) 0 x τ ^ 2 = ax * a - bx * b ∧
      2 * theta 0 τ ^ 2 = a * a + b * b ∧
      2 * thetaChar (1 / 2) 0 0 τ ^ 2 = a * a - b * b ∧
      2 * thetaChar 0 (1 / 2) x τ ^ 2 = b * ax + a * bx ∧
      2 * thetaChar (1 / 2) (1 / 2) x τ ^ 2 = a * bx - b * ax ∧
      thetaChar 0 (1 / 2) 0 τ ^ 2 = b * a := by
  have hτh : 0 < (τ / 2).im := by simpa [Complex.div_ofReal_im] using half_pos hτ
  have hτh1 : 0 < (τ / 2 + 1).im := by simpa using hτh
  have h1x := classical_second_order x hτh
  have h2x := classical_second_order_add x hτh
  have h10 := classical_second_order 0 hτh
  have h20 := classical_second_order_add 0 hτh
  have h3x := thetaChar_zero_half_zero_mul_theta x hτh
  have h4x := thetaChar_zero_half_zero_mul_theta x hτh1
  rw [show 2 * (τ / 2) = τ by ring] at h1x h2x h10 h20 h3x
  rw [show 2 * (τ / 2 + 1) = τ + 2 by ring, thetaChar_zero_half_add_one_tau,
    theta_add_one_tau, thetaChar_zero_half_add_two_tau, thetaChar_half_half_add_two_tau,
    mul_pow, Complex.I_sq, neg_one_mul, sub_neg_eq_add] at h4x
  have h30 := thetaChar_zero_half_zero_mul_theta 0 hτh
  rw [show 2 * (τ / 2) = τ by ring, thetaChar_half_half_zero] at h30
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h30
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h30.symm⟩
  · linear_combination h1x + h2x
  · linear_combination h2x - h1x
  · linear_combination h10 + h20
  · linear_combination h20 - h10
  · linear_combination -(h3x + h4x)
  · linear_combination h3x - h4x

/-- First fourth-order classical theta function identity. -/
theorem classical_fourth_order_one (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta x τ ^ 2 * theta 0 τ ^ 2 =
      thetaChar (1 / 2) 0 x τ ^ 2 * thetaChar (1 / 2) 0 0 τ ^ 2 +
        thetaChar 0 (1 / 2) x τ ^ 2 * thetaChar 0 (1 / 2) 0 τ ^ 2 := by
  obtain ⟨h2T, h2S, h2T0, h2S0, h2C, _, hV0⟩ := half_tau_sq_relations x hτ
  have hmul :
      4 * (theta x τ ^ 2 * theta 0 τ ^ 2 -
        (thetaChar (1 / 2) 0 x τ ^ 2 * thetaChar (1 / 2) 0 0 τ ^ 2 +
          thetaChar 0 (1 / 2) x τ ^ 2 * thetaChar 0 (1 / 2) 0 τ ^ 2)) = 0 := by
    calc
      4 * (theta x τ ^ 2 * theta 0 τ ^ 2 -
          (thetaChar (1 / 2) 0 x τ ^ 2 * thetaChar (1 / 2) 0 0 τ ^ 2 +
            thetaChar 0 (1 / 2) x τ ^ 2 * thetaChar 0 (1 / 2) 0 τ ^ 2))
          = (2 * theta x τ ^ 2) * (2 * theta 0 τ ^ 2) -
              (2 * thetaChar (1 / 2) 0 x τ ^ 2) * (2 * thetaChar (1 / 2) 0 0 τ ^ 2) -
              2 * (2 * thetaChar 0 (1 / 2) x τ ^ 2) * thetaChar 0 (1 / 2) 0 τ ^ 2 := by ring
      _ = 0 := by
        rw [h2T, h2T0, h2S, h2S0, h2C, hV0]
        ring
  exact sub_eq_zero.mp (mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (by simpa using hmul))

/-- Second fourth-order classical theta function identity (with corrected final factor
`theta 0 τ ^ 2`). -/
theorem classical_fourth_order_two (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta x τ ^ 2 * thetaChar (1 / 2) 0 0 τ ^ 2 =
      thetaChar (1 / 2) (1 / 2) x τ ^ 2 * thetaChar 0 (1 / 2) 0 τ ^ 2 +
        thetaChar (1 / 2) 0 x τ ^ 2 * theta 0 τ ^ 2 := by
  obtain ⟨h2T, h2S, h2T0, h2S0, _, h2U, hV0⟩ := half_tau_sq_relations x hτ
  have hmul :
      4 * (theta x τ ^ 2 * thetaChar (1 / 2) 0 0 τ ^ 2 -
        (thetaChar (1 / 2) (1 / 2) x τ ^ 2 * thetaChar 0 (1 / 2) 0 τ ^ 2 +
          thetaChar (1 / 2) 0 x τ ^ 2 * theta 0 τ ^ 2)) = 0 := by
    calc
      4 * (theta x τ ^ 2 * thetaChar (1 / 2) 0 0 τ ^ 2 -
          (thetaChar (1 / 2) (1 / 2) x τ ^ 2 * thetaChar 0 (1 / 2) 0 τ ^ 2 +
            thetaChar (1 / 2) 0 x τ ^ 2 * theta 0 τ ^ 2))
          = (2 * theta x τ ^ 2) * (2 * thetaChar (1 / 2) 0 0 τ ^ 2) -
              2 * (2 * thetaChar (1 / 2) (1 / 2) x τ ^ 2) * thetaChar 0 (1 / 2) 0 τ ^ 2 -
              (2 * thetaChar (1 / 2) 0 x τ ^ 2) * (2 * theta 0 τ ^ 2) := by ring
      _ = 0 := by
        rw [h2T, h2S0, h2U, hV0, h2S, h2T0]
        ring
  exact sub_eq_zero.mp (mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) (by simpa using hmul))

/-- Classical null identity for theta constants. -/
theorem classical_null_identity {τ : ℂ} (hτ : 0 < τ.im) :
    thetaChar (1 / 2) 0 0 τ ^ 4 + thetaChar 0 (1 / 2) 0 τ ^ 4 = theta 0 τ ^ 4 := by
  have h := classical_fourth_order_one 0 hτ
  linear_combination -h

/-! ### Classical Landen Identities -/

/-- First classical Landen identity (with corrected numerator factor
`thetaChar (1/2) (1/2) x τ`). -/
theorem landen_classical_odd (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaChar (1 / 2) (1 / 2) (2 * x) (2 * τ) =
      thetaChar (1 / 2) (1 / 2) x τ * thetaChar (1 / 2) 0 x τ / thetaChar 0 (1 / 2) 0 (2 * τ) := by
  have hτ2 : 0 < (2 * τ).im := by
    simpa [Complex.mul_im] using mul_pos zero_lt_two hτ
  have hsplit :=
    thetaChar_mul_thetaChar_eq_sum_of_parity
      (a₁ := 1 / 2) (b₁ := 1 / 2) (x₁ := x) (a₂ := 1 / 2) (b₂ := 0) (x₂ := x)
      (α₁ := 1 / 2) (β₁ := 1 / 2) (y₁ := 2 * x) (γ₁ := 0) (δ₁ := 1 / 2) (z₁ := 0)
      (α₂ := 1) (β₂ := 1 / 2) (y₂ := 2 * x) (γ₂ := 1 / 2) (δ₂ := 1 / 2) (z₂ := 0) hτ
      (fun p q ↦ by
        simp only [genThetaCharTerm_def, mul_one, ← Complex.exp_add]
        congr 1
        push_cast
        ring)
      (fun p q ↦ by
        simp only [genThetaCharTerm_def, mul_one, ← Complex.exp_add]
        congr 1
        push_cast
        ring)
  rw [thetaChar_half_half_zero, mul_zero, add_zero] at hsplit
  have hne : thetaChar 0 (1 / 2) 0 (2 * τ) ≠ 0 := thetaChar_zero_half_zero_ne_zero hτ2
  rw [eq_div_iff hne]
  exact hsplit.symm

/-- Second classical Landen identity for `theta 0 (2 * τ) ^ 2`. -/
theorem landen_classical_sq {τ : ℂ} (hτ : 0 < τ.im) :
    theta 0 (2 * τ) ^ 2 = (1 / 2 : ℂ) * (theta 0 τ ^ 2 + thetaChar 0 (1 / 2) 0 τ ^ 2) := by
  have h1 := classical_second_order 0 hτ
  have h2 := classical_second_order_add 0 hτ
  linear_combination (1 / 2 : ℂ) * (h1 + h2)

/-! ### Higher-Order and Even-Order Landen Transformations -/

/-- Landen transformation of degree `n = 3`. -/
theorem landen_n3 (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    2 * theta (3 * x) (9 * τ) ^ 2 -
        (thetaChar (1 / 3) 0 (3 * x) (9 * τ) + thetaChar (-1 / 3) 0 (3 * x) (9 * τ)) ^ 2 =
      thetaChar 0 (1 / 3) (2 * x) (2 * τ) * thetaChar 0 (-1 / 3) 0 (2 * τ) +
        thetaChar (1 / 2) (1 / 3) (2 * x) (2 * τ) * thetaChar (1 / 2) (-1 / 3) 0 (2 * τ) +
        thetaChar 0 (-1 / 3) (2 * x) (2 * τ) * thetaChar 0 (1 / 3) 0 (2 * τ) +
        thetaChar (1 / 2) (-1 / 3) (2 * x) (2 * τ) * thetaChar (1 / 2) (1 / 3) 0 (2 * τ) -
        (thetaChar (1 / 6) 0 (6 * x) (18 * τ) * thetaChar (-1 / 6) 0 0 (18 * τ) +
          thetaChar (2 / 3) 0 (6 * x) (18 * τ) * thetaChar (1 / 3) 0 0 (18 * τ)) -
        (thetaChar (-1 / 6) 0 (6 * x) (18 * τ) * thetaChar (1 / 6) 0 0 (18 * τ) +
          thetaChar (1 / 3) 0 (6 * x) (18 * τ) * thetaChar (2 / 3) 0 0 (18 * τ)) := by
  have hτ9 : 0 < (9 * τ).im := by
    simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 9) hτ
  have hshift23 : ∀ b y σ : ℂ, thetaChar (2 / 3) b y σ = thetaChar (-1 / 3) b y σ := by
    intro b y σ
    have h := thetaChar_int_add_left 1 (-1 / 3) b y σ
    rw [show (-1 / 3 : ℂ) + ((1 : ℤ) : ℂ) = 2 / 3 by norm_num] at h
    exact h
  have hT :
      theta x τ =
        theta (3 * x) (9 * τ) + thetaChar (1 / 3) 0 (3 * x) (9 * τ) +
          thetaChar (-1 / 3) 0 (3 * x) (9 * τ) := by
    rw [theta_def, thetaChar_eq_sum_mod 3 (by decide) 0 0 x hτ]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    simp only [Nat.cast_zero, add_zero, zero_div, Nat.cast_ofNat, mul_zero, Nat.cast_one,
      show (3 : ℂ) ^ 2 * τ = 9 * τ by ring]
    rw [← theta_def, hshift23, add_assoc]
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω3 : ω ^ 3 = 1 := by
    rw [← Complex.exp_nat_mul]
    simp only [Nat.cast_ofNat]
    rw [show (3 : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by ring,
      Complex.exp_two_pi_mul_I]
  have hωne : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hdiv : (1 / 3 : ℂ) = (k : ℂ) := by
      apply mul_right_cancel₀ hpi
      linear_combination hk
    have hkint : (1 : ℤ) = 3 * k := by
      have hcast : ((1 : ℤ) : ℂ) = ((3 * k : ℤ) : ℂ) := by
        push_cast
        linear_combination 3 * hdiv
      exact Int.cast_injective hcast
    omega
  have hωsum : ω + ω⁻¹ = -1 := by
    have hpoly : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      linear_combination hω3
    have hquad : ω ^ 2 + ω + 1 = 0 :=
      (mul_eq_zero.mp hpoly).resolve_left (sub_ne_zero.mpr hωne)
    have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
    have hmul : ω * (ω + ω⁻¹ + 1) = 0 := by
      calc
        ω * (ω + ω⁻¹ + 1) = ω ^ 2 + ω * ω⁻¹ + ω := by ring
        _ = ω ^ 2 + 1 + ω := by rw [mul_inv_cancel₀ hω0]
        _ = ω ^ 2 + ω + 1 := by ring
        _ = 0 := hquad
    have hlin := (mul_eq_zero.mp hmul).resolve_left hω0
    linear_combination hlin
  have hadd1 : ∀ a y σ : ℂ,
      thetaChar a 1 y σ = Complex.exp (2 * Real.pi * Complex.I * a) * thetaChar a 0 y σ := by
    intro a y σ
    simpa using thetaChar_add_one_right a 0 y σ
  have haddm1 : ∀ a y σ : ℂ,
      thetaChar a ((-1 : ℤ) : ℂ) y σ =
        Complex.exp (2 * Real.pi * Complex.I * a * ((-1 : ℤ) : ℂ)) * thetaChar a 0 y σ := by
    intro a y σ
    simpa using thetaChar_add_int_right (-1) a 0 y σ
  have hB1 :
      thetaChar 0 (1 / 3) x τ =
        theta (3 * x) (9 * τ) + ω * thetaChar (1 / 3) 0 (3 * x) (9 * τ) +
          ω⁻¹ * thetaChar (-1 / 3) 0 (3 * x) (9 * τ) := by
    rw [thetaChar_eq_sum_mod 3 (by decide) 0 (1 / 3) x hτ]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    simp only [Nat.cast_zero, add_zero, zero_div, Nat.cast_ofNat, Nat.cast_one,
      show (3 : ℂ) * (1 / 3 : ℂ) = 1 by norm_num,
      show (3 : ℂ) ^ 2 * τ = 9 * τ by ring]
    rw [hshift23, hadd1, hadd1, hadd1, mul_zero, Complex.exp_zero, one_mul, ← theta_def]
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (1 / 3)) = ω := by
      congr 1; ring
    have hexp2 : Complex.exp (2 * Real.pi * Complex.I * (-1 / 3)) = ω⁻¹ := by
      rw [← Complex.exp_neg]
      congr 1; ring
    rw [hexp1, hexp2, add_assoc]
  have hB2 :
      thetaChar 0 (-1 / 3) x τ =
        theta (3 * x) (9 * τ) + ω⁻¹ * thetaChar (1 / 3) 0 (3 * x) (9 * τ) +
          ω * thetaChar (-1 / 3) 0 (3 * x) (9 * τ) := by
    rw [thetaChar_eq_sum_mod 3 (by decide) 0 (-1 / 3) x hτ]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add]
    simp only [Nat.cast_zero, add_zero, zero_div, Nat.cast_ofNat, Nat.cast_one,
      show (3 : ℂ) * (-1 / 3 : ℂ) = ((-1 : ℤ) : ℂ) by norm_num,
      show (3 : ℂ) ^ 2 * τ = 9 * τ by ring]
    rw [hshift23, haddm1, haddm1, haddm1, mul_zero, zero_mul, Complex.exp_zero, one_mul,
      ← theta_def]
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (1 / 3) * ((-1 : ℤ) : ℂ)) = ω⁻¹ := by
      rw [← Complex.exp_neg]
      congr 1; push_cast; ring
    have hexp2 : Complex.exp (2 * Real.pi * Complex.I * (-1 / 3) * ((-1 : ℤ) : ℂ)) = ω := by
      congr 1; push_cast; ring
    rw [hexp1, hexp2, add_assoc]
  have hcomb :
      thetaChar 0 (1 / 3) x τ + thetaChar 0 (-1 / 3) x τ =
        2 * theta (3 * x) (9 * τ) -
          (thetaChar (1 / 3) 0 (3 * x) (9 * τ) + thetaChar (-1 / 3) 0 (3 * x) (9 * τ)) := by
    rw [hB1, hB2]
    linear_combination
      (thetaChar (1 / 3) 0 (3 * x) (9 * τ) + thetaChar (-1 / 3) 0 (3 * x) (9 * τ)) * hωsum
  have hL2 :
      2 * theta (3 * x) (9 * τ) ^ 2 -
          (thetaChar (1 / 3) 0 (3 * x) (9 * τ) + thetaChar (-1 / 3) 0 (3 * x) (9 * τ)) ^ 2 +
          theta (3 * x) (9 * τ) *
            (thetaChar (1 / 3) 0 (3 * x) (9 * τ) + thetaChar (-1 / 3) 0 (3 * x) (9 * τ)) =
        theta x τ * (thetaChar 0 (1 / 3) x τ + thetaChar 0 (-1 / 3) x τ) := by
    rw [hT, hcomb]
    ring
  have hp1 := theta_mul_thetaChar_zero_third x hτ
  have hp2 := theta_mul_thetaChar_zero_neg_third x hτ
  have hp3 := theta_mul_thetaChar_third_zero (3 * x) hτ9
  have hp4 := theta_mul_thetaChar_neg_third_zero (3 * x) hτ9
  rw [show 2 * (3 * x) = 6 * x by ring, show 2 * (9 * τ) = 18 * τ by ring] at hp3 hp4
  linear_combination hL2 + hp1 + hp2 - hp3 - hp4

/-- Even-order Landen transformation for every even `n ≥ 2` (with corrected right-hand side
`thetaChar 0 (1/2) x τ * thetaChar 0 (1/2) 0 τ`). -/
theorem landen_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (∑ k ∈ Finset.range (n / 2),
        thetaChar (2 * (k : ℂ) / n) 0 (n * x / 2) ((n : ℂ) ^ 2 * τ / 2)) ^ 2 -
      (∑ k ∈ Finset.range (n / 2),
        thetaChar ((2 * (k : ℂ) + 1) / n) 0 (n * x / 2) ((n : ℂ) ^ 2 * τ / 2)) ^ 2 =
      thetaChar 0 (1 / 2) x τ * thetaChar 0 (1 / 2) 0 τ := by
  obtain ⟨m, hm⟩ := heven
  have hm_eq : n / 2 = m := by omega
  have hm_pos : 0 < m := by omega
  have hn_cast : (n : ℂ) = 2 * (m : ℂ) := by
    have h : n = 2 * m := by omega
    exact_mod_cast h
  have hτ2 : 0 < (2 * τ).im := by
    simpa [Complex.mul_im] using mul_pos zero_lt_two hτ
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hEvenSum :
      (∑ k ∈ Finset.range (n / 2),
          thetaChar (2 * (k : ℂ) / n) 0 (n * x / 2) ((n : ℂ) ^ 2 * τ / 2)) =
        theta x (2 * τ) := by
    rw [hm_eq, theta_def, thetaChar_eq_sum_mod m hm_pos 0 0 x hτ2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ha : 2 * (k : ℂ) / (2 * (m : ℂ)) = ((k : ℂ) + 0) / (m : ℂ) := by
      field_simp [hm0]
      ring
    have hx : 2 * (m : ℂ) * x / 2 = (m : ℂ) * x := by ring
    have hτ' : (2 * (m : ℂ)) ^ 2 * τ / 2 = (m : ℂ) ^ 2 * (2 * τ) := by ring
    rw [hn_cast, ha, hx, hτ', mul_zero]
  have hOddSum :
      (∑ k ∈ Finset.range (n / 2),
          thetaChar ((2 * (k : ℂ) + 1) / n) 0 (n * x / 2) ((n : ℂ) ^ 2 * τ / 2)) =
        thetaChar (1 / 2) 0 x (2 * τ) := by
    rw [hm_eq, thetaChar_eq_sum_mod m hm_pos (1 / 2) 0 x hτ2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have ha : (2 * (k : ℂ) + 1) / (2 * (m : ℂ)) = ((k : ℂ) + 1 / 2) / (m : ℂ) := by
      field_simp [hm0]
    have hx : 2 * (m : ℂ) * x / 2 = (m : ℂ) * x := by ring
    have hτ' : (2 * (m : ℂ)) ^ 2 * τ / 2 = (m : ℂ) ^ 2 * (2 * τ) := by ring
    rw [hn_cast, ha, hx, hτ', mul_zero]
  rw [hEvenSum, hOddSum]
  exact classical_second_order x hτ

/-- Landen transformation of degree `n = 4`. -/
theorem landen_n4 (x : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    (theta (2 * x) (8 * τ) + thetaChar (1 / 2) 0 (2 * x) (8 * τ)) ^ 2 -
      (thetaChar (1 / 4) 0 (2 * x) (8 * τ) + thetaChar (3 / 4) 0 (2 * x) (8 * τ)) ^ 2 =
      thetaChar 0 (1 / 2) x τ * thetaChar 0 (1 / 2) 0 τ := by
  have h := landen_even (n := 4) (by decide) ⟨2, rfl⟩ x hτ
  rw [show (4 / 2 : ℕ) = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at h
  simp only [Nat.cast_zero, mul_zero, zero_div, Nat.cast_ofNat, zero_add, Nat.cast_one,
    show (4 : ℂ) * x / 2 = 2 * x by ring, show (4 : ℂ) ^ 2 * τ / 2 = 8 * τ by ring,
    show (2 : ℂ) * 1 / 4 = 1 / 2 by norm_num, show (2 : ℂ) * 1 + 1 = 3 by norm_num,
    ← theta_def] at h
  exact h

end Papers.arxiv_2312_05844

end
