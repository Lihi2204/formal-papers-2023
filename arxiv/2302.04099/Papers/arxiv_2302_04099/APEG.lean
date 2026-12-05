module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh,
   "Extragradient-Type Methods with O(1/k) Last-Iterate Convergence Rates for Co-Hypomonotone
   Inclusions", arXiv:2302.04099 (v2), https://arxiv.org/abs/2302.04099v2. Original paper
   copyright (c) 2023 Quoc Tran-Dinh, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2302_04099.APEGDefs

/-!
# Nesterov's Accelerated Past Forward-Backward-Forward Splitting (APEG)

Formalization of Section 4.2 of Quoc Tran-Dinh,
*"Extragradient-Type Methods with O(1/k) Last-Iterate Convergence Rates for Co-Hypomonotone
Inclusions"* (`arXiv:2302.04099v2`), establishing the Lyapunov potential lower bound, monotone
potential descent, and $O(1/k)$ last-iterate convergence rates for the Accelerated Past
Extragradient / Past-FBFS (`APEG`) method on arbitrary real inner product spaces $H$.

## Main declarations

- **Potential lower bound**: `Papers.arxiv_2302_04099.IsAPEGSeq.potential_lower_bound`.
- **Convergence rates & witness**: `Papers.arxiv_2302_04099.apeg_convergence`,
  `Papers.arxiv_2302_04099.apeg_convergence_fbResidual`,
  `Papers.arxiv_2302_04099.exists_nontrivial_apeg_convergence_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.04099v2`, Section 4.2):
- `\eqref{eq:Nes_coPEAG_potential_func}`: `IsAPEGSeq.potential_lower_bound`.
- `\label{th:AcPEG_convergence}` (`\eqref{eq:AcPEG_convergence}`,
  `\eqref{eq:AcPEG_convergence_b}`): `apeg_convergence`, `apeg_convergence_fbResidual`.
- Intended-domain non-vacuity: `exists_nontrivial_apeg_convergence_witness`.

## Formalization Notes

None in the statements of `\label{th:AcPEG_convergence}` and `\label{re:choice_of_param1}`
under the paper's $\rho \ge 0$ co-hypomonotone setting. Formalization notes: at $k = 0$, the proof
in `main.tex` applies co-hypomonotonicity between $w^0$ and $w^{-1}$ without defining $x^{-1}$, and
for $L \ge 0$ divides by $M = 2(1+\omega)L^2$; we verify the $k = 0$ descent directly by the exact
identity $\hat{\mathcal{P}}_0 - \hat{\mathcal{P}}_1 = 2\gamma(3\gamma + \rho)\|w^0\|^2$ and handle
$L = 0$ by an explicit sum-of-squares identity.
-/

public section

namespace Papers.arxiv_2302_04099

open MonotoneOperator Set
open scoped InnerProductSpace NNReal

/-! ### Co-Hypomonotone Potential Lower Bound -/

section Potential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Co-hypomonotone lower bound on `apegPotential` for every $k \ge 1$. -/
theorem IsAPEGSeq.potential_lower_bound {a b c t : ℕ → ℝ} {F : H → H} {T : H → Set H}
    {γ η ρ : ℝ} {ηHat θ ν : ℕ → ℝ} {x y z wHat : ℕ → H} {wHatPrev0 xStar : H}
    (h : IsAPEGSeq F T γ η ηHat θ ν x y z wHat wHatPrev0) (hη : η ≠ 0)
    (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T))
    (hγ : 0 < γ) {k : ℕ} (hk : 1 ≤ k) (ht : 0 < t k) (hb : 0 < b k) :
    (a k - b k ^ 2 / (4 * t k ^ 2) - (3 * γ + 2 * ρ) * b k / (2 * t k)) *
        ‖apegW F x y wHat (k - 1)‖ ^ 2 +
      (c k - γ * b k / (2 * t k)) * ‖apegW F x y wHat (k - 1) - wHat (k - 1)‖ ^ 2 ≤
    apegPotential a b c t F x y z wHat wHatPrev0 xStar k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  set w := apegW F x y wHat m
  set u := z (m + 1) + t (m + 1) • (y (m + 1) - z (m + 1)) - xStar
  set s : ℝ := b (m + 1) / (2 * t (m + 1))
  have hm : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  have hsq_nonneg : 0 ≤ ‖u - s • w‖ ^ 2 := sq_nonneg _
  have hu_decomp : u = (x m - xStar) - γ • wHat m + t (m + 1) • (y (m + 1) - z (m + 1)) := by
    dsimp only [u]
    rw [h.z_succ m]
    abel
  have hinner_u : ⟪u, w⟫_ℝ =
      ⟪w, x m - xStar⟫_ℝ - γ * ⟪w, wHat m⟫_ℝ - t (m + 1) * ⟪w, z (m + 1) - y (m + 1)⟫_ℝ := by
    rw [hu_decomp, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (x m - xStar) w, real_inner_comm (wHat m) w,
      show y (m + 1) - z (m + 1) = -(z (m + 1) - y (m + 1)) by abel,
      inner_neg_left, real_inner_comm (z (m + 1) - y (m + 1)) w]
    ring
  have hsq_expand : ‖u - s • w‖ ^ 2 = ‖u‖ ^ 2 - 2 * s * ⟪u, w⟫_ℝ + s ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  have hco_ineq : -ρ * ‖w‖ ^ 2 ≤ ⟪w, x m - xStar⟫_ℝ := by
    simpa only [sub_zero] using hco (h.w_mem hη m) (mem_zeroSet_iff.mp hxStar)
  have hyoung : -(3 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2 : ℝ) * ‖w - wHat m‖ ^ 2 ≤ -⟪w, wHat m⟫_ℝ := by
    have hadd : 0 ≤ ‖w + (w - wHat m)‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, inner_sub_right, real_inner_self_eq_norm_sq] at hadd
    linarith
  have hco_scaled : (b (m + 1) / t (m + 1)) * (-ρ * ‖w‖ ^ 2) ≤
      (b (m + 1) / t (m + 1)) * ⟪w, x m - xStar⟫_ℝ :=
    mul_le_mul_of_nonneg_left hco_ineq (div_pos hb ht).le
  have hyoung_scaled :
      (γ * b (m + 1) / t (m + 1)) * (-(3 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2 : ℝ) * ‖w - wHat m‖ ^ 2) ≤
        (γ * b (m + 1) / t (m + 1)) * (-⟪w, wHat m⟫_ℝ) :=
    mul_le_mul_of_nonneg_left hyoung (div_pos (mul_pos hγ hb) ht).le
  have hpot_id : apegPotential a b c t F x y z wHat wHatPrev0 xStar (m + 1) =
      ‖u - s • w‖ ^ 2 + (a (m + 1) - b (m + 1) ^ 2 / (4 * t (m + 1) ^ 2)) * ‖w‖ ^ 2 +
        (b (m + 1) / t (m + 1)) * ⟪w, x m - xStar⟫_ℝ +
        (γ * b (m + 1) / t (m + 1)) * (-⟪w, wHat m⟫_ℝ) +
        c (m + 1) * ‖w - wHat m‖ ^ 2 := by
    rw [apegPotential_apply, apegWPrev_succ, apegPrev_succ, hsq_expand, hinner_u]
    dsimp only [s, u, w]
    field_simp [ht.ne']
    ring
  rw [hm]
  dsimp only [w] at hpot_id hco_scaled hyoung_scaled
  have hsub_eq1 : (b (m + 1) / t (m + 1)) * (-ρ * ‖apegW F x y wHat m‖ ^ 2) +
      (γ * b (m + 1) / t (m + 1)) * (-(3 / 2 : ℝ) * ‖apegW F x y wHat m‖ ^ 2 -
        (1 / 2 : ℝ) * ‖apegW F x y wHat m - wHat m‖ ^ 2) =
      -((3 * γ + 2 * ρ) * b (m + 1) / (2 * t (m + 1))) * ‖apegW F x y wHat m‖ ^ 2 -
        (γ * b (m + 1) / (2 * t (m + 1))) * ‖apegW F x y wHat m - wHat m‖ ^ 2 := by
    field_simp [ht.ne']; ring
  linarith

end Potential

/-! ### Convergence Analysis of APEG -/

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def apegB (γ : ℝ) (k : ℕ) : ℝ :=
  γ * ((k : ℝ) + 1) * ((k : ℝ) + 2)

private noncomputable def apegA (γ ρ : ℝ) (k : ℕ) : ℝ :=
  γ * ((k : ℝ) + 1) * (γ * (k : ℝ) + 5 * γ + 2 * ρ) / 2

private noncomputable def apegC (γ ρ : ℝ) (k : ℕ) : ℝ :=
  γ * ((k : ℝ) + 1) * ((31 * γ + 20 * ρ) * ((k : ℝ) + 1) + γ) / 2

private lemma apegB_pos {γ : ℝ} (hγ : 0 < γ) (k : ℕ) : 0 < apegB γ k := by
  rw [apegB]; positivity

private lemma apegB_succ_mul_theta (γ : ℝ) (k : ℕ) :
    apegB γ (k + 1) * apegTheta k = apegB γ k := by
  rw [apegB, apegB, apegTheta_apply, apegT_apply, apegT_apply]
  have hpos : (k : ℝ) + 3 ≠ 0 := by positivity
  push_cast
  field_simp [hpos]
  ring

private lemma apegPotential_zero_eq {F : H → H} {T : H → Set H} {γ ρ : ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 xStar : H}
    (h : IsAPEGSeq F T γ (apegEta γ ρ) (apegEtaHat (apegEta γ ρ)) apegTheta apegNu
      x y z wHat wHatPrev0)
    (hγ : 0 < γ) (hρ : 0 ≤ ρ) :
    apegPotential (apegA γ ρ) (apegB γ) (apegC γ ρ) apegT F x y z wHat wHatPrev0 xStar 0 =
      ‖x 0 - xStar‖ ^ 2 + 2 * γ * (5 * γ + 2 * ρ) * ‖apegW F x y wHat 0‖ ^ 2 := by
  have hη : apegEta γ ρ ≠ 0 := (apegEta_pos hγ hρ).ne'
  have hwPrev : wHatPrev0 = (2 : ℝ) • apegW F x y wHat 0 := by
    rw [h.wHatPrev_zero, apegEtaHat_zero, h.wHat_zero_eq_w_zero]
    have hdiv : apegEta γ ρ / (apegEta γ ρ / 2) = 2 := by field_simp [hη]
    rw [hdiv]
  rw [apegPotential_apply, apegWPrev_zero, apegPrev_zero, hwPrev, h.y_zero, h.z_zero]
  simp only [sub_self, inner_zero_right, mul_zero, smul_zero, add_zero, norm_zero,
    zero_pow two_ne_zero, norm_smul, Real.norm_ofNat, mul_pow, apegA]
  norm_num
  ring

private lemma apegPotential_one_eq {F : H → H} {T : H → Set H} {γ ρ : ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 xStar : H}
    (h : IsAPEGSeq F T γ (apegEta γ ρ) (apegEtaHat (apegEta γ ρ)) apegTheta apegNu
      x y z wHat wHatPrev0) :
    apegPotential (apegA γ ρ) (apegB γ) (apegC γ ρ) apegT F x y z wHat wHatPrev0 xStar 1 =
      ‖x 0 - xStar‖ ^ 2 + 2 * γ * (2 * γ + ρ) * ‖apegW F x y wHat 0‖ ^ 2 := by
  have hz1 : z 1 = x 0 - γ • apegW F x y wHat 0 := by
    rw [h.z_succ 0, h.wHat_zero_eq_w_zero]
  have hy1 : y 1 = x 0 - (2 * γ / 3 : ℝ) • apegW F x y wHat 0 := by
    rw [h.y_succ 0, hz1, h.z_zero, h.y_zero, apegTheta_apply, apegNu_apply, apegT_apply,
      apegT_apply]
    norm_num
    module
  have hzy1 : z 1 - y 1 = (-(γ / 3) : ℝ) • apegW F x y wHat 0 := by
    rw [hz1, hy1]
    module
  have hmid : z 1 + apegT 1 • (y 1 - z 1) - xStar = x 0 - xStar := by
    rw [hz1, hy1, apegT_apply]
    norm_num
    module
  rw [apegPotential_apply, apegWPrev_succ, apegPrev_succ, hmid, hzy1]
  simp only [h.wHat_zero_eq_w_zero, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    add_zero, real_inner_smul_right, real_inner_self_eq_norm_sq, apegA, apegB]
  norm_num
  ring

private lemma apegPotential_zero_sub_one {F : H → H} {T : H → Set H} {γ ρ : ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 xStar : H}
    (h : IsAPEGSeq F T γ (apegEta γ ρ) (apegEtaHat (apegEta γ ρ)) apegTheta apegNu
      x y z wHat wHatPrev0)
    (hγ : 0 < γ) (hρ : 0 ≤ ρ) :
    apegPotential (apegA γ ρ) (apegB γ) (apegC γ ρ) apegT F x y z wHat wHatPrev0 xStar 1 ≤
      apegPotential (apegA γ ρ) (apegB γ) (apegC γ ρ) apegT F x y z wHat wHatPrev0 xStar 0 := by
  rw [apegPotential_zero_eq h hγ hρ, apegPotential_one_eq h]
  have hnonneg : 0 ≤ 2 * γ * (3 * γ + ρ) * ‖apegW F x y wHat 0‖ ^ 2 := by positivity
  linarith

private lemma apegPotential_lower_bound_succ {F : H → H} {T : H → Set H} {γ ρ : ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 xStar : H}
    (h : IsAPEGSeq F T γ (apegEta γ ρ) (apegEtaHat (apegEta γ ρ)) apegTheta apegNu
      x y z wHat wHatPrev0)
    (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T))
    (hγ : 0 < γ) (hρ : 0 ≤ ρ) (k : ℕ) :
    γ ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 4) / 4 * ‖apegW F x y wHat k‖ ^ 2 ≤
      apegPotential (apegA γ ρ) (apegB γ) (apegC γ ρ) apegT F x y z wHat wHatPrev0 xStar
        (k + 1) := by
  have hlb := h.potential_lower_bound (a := apegA γ ρ) (b := apegB γ) (c := apegC γ ρ)
    (t := apegT) (apegEta_pos hγ hρ).ne' hco hxStar hγ (Nat.le_add_left 1 k)
    (apegT_pos (k + 1)) (apegB_pos hγ (k + 1))
  rw [Nat.add_sub_cancel] at hlb
  have ha : apegA γ ρ (k + 1) - apegB γ (k + 1) ^ 2 / (4 * apegT (k + 1) ^ 2) -
      (3 * γ + 2 * ρ) * apegB γ (k + 1) / (2 * apegT (k + 1)) =
      γ ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 4) / 4 := by
    rw [apegA, apegB, apegT_apply]
    have hpos : (k : ℝ) + 3 ≠ 0 := by positivity
    push_cast
    field_simp [hpos]
    ring
  have hc : apegC γ ρ (k + 1) - γ * apegB γ (k + 1) / (2 * apegT (k + 1)) =
      (31 * γ + 20 * ρ) * γ * ((k : ℝ) + 2) ^ 2 / 2 := by
    rw [apegC, apegB, apegT_apply]
    have hpos : (k : ℝ) + 3 ≠ 0 := by positivity
    push_cast
    field_simp [hpos]
    ring
  have hc_nonneg : 0 ≤ (apegC γ ρ (k + 1) - γ * apegB γ (k + 1) / (2 * apegT (k + 1))) *
      ‖apegW F x y wHat k - wHat k‖ ^ 2 := by
    rw [hc]
    positivity
  rw [ha] at hlb
  linarith

private lemma apeg_norm_vec_eq {F : H → H} {T : H → Set H} {γ η : ℝ} {ηHat : ℕ → ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 : H}
    (h : IsAPEGSeq F T γ η ηHat apegTheta apegNu x y z wHat wHatPrev0) (k : ℕ) :
    z (k + 1) + apegT (k + 1) • (y (k + 1) - z (k + 1)) = z k + apegT k • (y k - z k) := by
  have hpos : (k : ℝ) + 3 ≠ 0 := by positivity
  have h1 : apegT (k + 1) * apegTheta k = apegT k - 1 := by
    rw [apegTheta_apply, apegT_apply, apegT_apply]
    push_cast
    field_simp [hpos]
  have h2 : apegT (k + 1) * apegNu k = apegT k := by
    rw [apegNu_apply, apegT_apply, apegT_apply]
    push_cast
    field_simp [hpos]
  rw [h.y_succ k,
    show z (k + 1) + apegTheta k • (z (k + 1) - z k) + apegNu k • (y k - z (k + 1)) - z (k + 1) =
      apegTheta k • (z (k + 1) - z k) + apegNu k • (y k - z (k + 1)) by abel,
    smul_add, smul_smul, smul_smul, h1, h2]
  module

private lemma apegPotential_succ_diff_eq {F : H → H} {T : H → Set H} {γ ρ : ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 xStar : H}
    (h : IsAPEGSeq F T γ (apegEta γ ρ) (apegEtaHat (apegEta γ ρ)) apegTheta apegNu
      x y z wHat wHatPrev0) (m : ℕ) :
    apegPotential (apegA γ ρ) (apegB γ) (apegC γ ρ) apegT F x y z wHat wHatPrev0 xStar (m + 1) -
      apegPotential (apegA γ ρ) (apegB γ) (apegC γ ρ) apegT F x y z wHat wHatPrev0 xStar (m + 2) =
      apegA γ ρ (m + 1) * ‖apegW F x y wHat m‖ ^ 2 -
        apegA γ ρ (m + 2) * ‖apegW F x y wHat (m + 1)‖ ^ 2 +
        apegC γ ρ (m + 1) * ‖apegW F x y wHat m - wHat m‖ ^ 2 -
        apegC γ ρ (m + 2) * ‖apegW F x y wHat (m + 1) - wHat (m + 1)‖ ^ 2 +
        apegB γ (m + 1) * ⟪apegW F x y wHat (m + 1) - apegW F x y wHat m, z (m + 2) - z (m + 1)⟫_ℝ +
        apegB γ (m + 2) *
          ⟪apegNu (m + 1) • apegW F x y wHat (m + 1) - apegTheta (m + 1) • apegW F x y wHat m,
            y (m + 1) - z (m + 2)⟫_ℝ := by
  have hnorm_eq :
      z (m + 2) + apegT (m + 2) • (y (m + 2) - z (m + 2)) - xStar =
        z (m + 1) + apegT (m + 1) • (y (m + 1) - z (m + 1)) - xStar := by
    rw [apeg_norm_vec_eq h (m + 1)]
  have hb_rel := apegB_succ_mul_theta γ (m + 1)
  have hzy : z (m + 2) - y (m + 2) =
      -(apegTheta (m + 1) • (z (m + 2) - z (m + 1)) +
        apegNu (m + 1) • (y (m + 1) - z (m + 2))) := by
    rw [h.y_succ (m + 1)]
    abel
  have hinner_diff :
      apegB γ (m + 1) * ⟪apegW F x y wHat m, z (m + 1) - y (m + 1)⟫_ℝ -
        apegB γ (m + 2) * ⟪apegW F x y wHat (m + 1), z (m + 2) - y (m + 2)⟫_ℝ =
      apegB γ (m + 1) *
          ⟪apegW F x y wHat (m + 1) - apegW F x y wHat m, z (m + 2) - z (m + 1)⟫_ℝ +
        apegB γ (m + 2) *
          ⟪apegNu (m + 1) • apegW F x y wHat (m + 1) - apegTheta (m + 1) • apegW F x y wHat m,
            y (m + 1) - z (m + 2)⟫_ℝ := by
    rw [hzy, inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      show z (m + 1) - y (m + 1) = -((z (m + 2) - z (m + 1)) + (y (m + 1) - z (m + 2))) by abel,
      inner_neg_right, inner_add_right]
    rw [← hb_rel]
    ring
  rw [apegPotential_apply, apegPotential_apply, apegWPrev_succ, apegWPrev_succ, apegPrev_succ,
    apegPrev_succ, hnorm_eq]
  linarith

private lemma apeg_z_diff_lower {F : H → H} {T : H → Set H} {γ ρ : ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 : H}
    (h : IsAPEGSeq F T γ (apegEta γ ρ) (apegEtaHat (apegEta γ ρ)) apegTheta apegNu
      x y z wHat wHatPrev0)
    (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T)) (hγ : 0 < γ) (hρ : 0 ≤ ρ) (m : ℕ) :
    -(2 * γ + ρ) * ‖apegW F x y wHat (m + 1) - apegW F x y wHat m‖ ^ 2 -
        (γ / 2) * ‖apegW F x y wHat (m + 1) - wHat (m + 1)‖ ^ 2 -
        (γ / 2) * ‖apegW F x y wHat m - wHat m‖ ^ 2 ≤
      ⟪apegW F x y wHat (m + 1) - apegW F x y wHat m, z (m + 2) - z (m + 1)⟫_ℝ := by
  have hη : apegEta γ ρ ≠ 0 := (apegEta_pos hγ hρ).ne'
  set w0 := apegW F x y wHat m
  set w1 := apegW F x y wHat (m + 1)
  have hco_m : -ρ * ‖w1 - w0‖ ^ 2 ≤ ⟪w1 - w0, x (m + 1) - x m⟫_ℝ :=
    hco (h.w_mem hη (m + 1)) (h.w_mem hη m)
  have hz_eq : z (m + 2) - z (m + 1) =
      (x (m + 1) - x m) - γ • (w1 - w0) + γ • (w1 - wHat (m + 1)) - γ • (w0 - wHat m) := by
    rw [h.z_succ (m + 1), h.z_succ m]
    module
  have hy1 : -(1 / 2 : ℝ) * ‖w1 - w0‖ ^ 2 - (1 / 2 : ℝ) * ‖w1 - wHat (m + 1)‖ ^ 2 ≤
      ⟪w1 - w0, w1 - wHat (m + 1)⟫_ℝ := by
    have hsq : 0 ≤ ‖(w1 - w0) + (w1 - wHat (m + 1))‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real] at hsq
    linarith
  have hy2 : -(1 / 2 : ℝ) * ‖w1 - w0‖ ^ 2 - (1 / 2 : ℝ) * ‖w0 - wHat m‖ ^ 2 ≤
      -⟪w1 - w0, w0 - wHat m⟫_ℝ := by
    have hsq : 0 ≤ ‖(w1 - w0) - (w0 - wHat m)‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq
    linarith
  have h1 := mul_le_mul_of_nonneg_left hy1 hγ.le
  have h2 := mul_le_mul_of_nonneg_left hy2 hγ.le
  rw [hz_eq, inner_sub_right, inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith

private lemma apeg_y_sub_z_eq {F : H → H} {T : H → Set H} {γ ρ : ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 : H}
    (h : IsAPEGSeq F T γ (apegEta γ ρ) (apegEtaHat (apegEta γ ρ)) apegTheta apegNu
      x y z wHat wHatPrev0)
    (hη : apegEta γ ρ ≠ 0) (m : ℕ) :
    y (m + 1) - z (m + 2) =
      (γ • apegW F x y wHat (m + 1) + apegEta γ ρ • wHat (m + 1) -
          apegEtaHat (apegEta γ ρ) (m + 1) • apegW F x y wHat m) -
        γ • (apegW F x y wHat (m + 1) - wHat (m + 1)) +
        apegEtaHat (apegEta γ ρ) (m + 1) • (apegW F x y wHat m - wHat m) := by
  have hw := congrArg (apegEta γ ρ • ·) (h.wHat_eq (m + 1))
  rw [smul_inv_smul₀ hη, apegPrev_succ] at hw
  have hyx : y (m + 1) - x (m + 1) =
      apegEta γ ρ • wHat (m + 1) - apegEtaHat (apegEta γ ρ) (m + 1) • wHat m := by
    rw [hw]; abel
  rw [h.z_succ (m + 1),
    show y (m + 1) - (x (m + 1) - γ • wHat (m + 1)) =
      (y (m + 1) - x (m + 1)) + γ • wHat (m + 1) by abel,
    hyx]
  module

private lemma apeg_inner_pair_young {u v : H} {α c : ℝ} (hα : 0 < α) :
    -(α / 2) * ‖u‖ ^ 2 - (c ^ 2 / (2 * α)) * ‖v‖ ^ 2 ≤ ⟪u, c • v⟫_ℝ := by
  have hsq : 0 ≤ (α / 2) * ‖u + (c / α) • v‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
  have h1 : (α / 2) * (2 * ((c / α) * ⟪u, v⟫_ℝ)) = ⟪u, c • v⟫_ℝ := by
    rw [real_inner_smul_right]; field_simp [hα.ne']
  have h2 : (α / 2) * ((c / α) ^ 2 * ‖v‖ ^ 2) = (c ^ 2 / (2 * α)) * ‖v‖ ^ 2 := by
    field_simp [hα.ne']
  linarith

private lemma apeg_cross_lower {F : H → H} {T : H → Set H} {γ ρ : ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 : H}
    (h : IsAPEGSeq F T γ (apegEta γ ρ) (apegEtaHat (apegEta γ ρ)) apegTheta apegNu
      x y z wHat wHatPrev0)
    (hγ : 0 < γ) (hρ : 0 ≤ ρ) (m : ℕ) :
    let η := apegEta γ ρ
    let ηHat1 := apegEtaHat η (m + 1)
    let ν1 := apegNu (m + 1)
    let θ1 := apegTheta (m + 1)
    let β := 3 * γ + 2 * ρ
    let w0 := apegW F x y wHat m
    let w1 := apegW F x y wHat (m + 1)
    γ * ν1 * ‖w1‖ ^ 2 + ηHat1 * θ1 * ‖w0‖ ^ 2 - (ηHat1 * ν1 + γ * θ1) * ⟪w1, w0⟫_ℝ -
        η * θ1 * ⟪wHat (m + 1), w0⟫_ℝ + η * ν1 * ⟪w1, wHat (m + 1)⟫_ℝ -
        (β / (2 * ν1)) * ‖ν1 • w1 - θ1 • w0‖ ^ 2 -
        (γ ^ 2 * ν1 / β) * ‖w1 - wHat (m + 1)‖ ^ 2 -
        (ηHat1 ^ 2 * ν1 / β) * ‖w0 - wHat m‖ ^ 2 ≤
      ⟪ν1 • w1 - θ1 • w0, y (m + 1) - z (m + 2)⟫_ℝ := by
  intro η ηHat1 ν1 θ1 β w0 w1
  have hη_pos : 0 < η := apegEta_pos hγ hρ
  have hν_pos : 0 < ν1 := apegNu_pos (m + 1)
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hα_pos : 0 < β / (2 * ν1) := div_pos hβ_pos (by positivity)
  have hyz := apeg_y_sub_z_eq h hη_pos.ne' m
  set u := ν1 • w1 - θ1 • w0
  have he1 := apeg_inner_pair_young (u := u) (v := w1 - wHat (m + 1)) (c := -γ) hα_pos
  have he2 := apeg_inner_pair_young (u := u) (v := w0 - wHat m) (c := ηHat1) hα_pos
  have hc1 : (-γ) ^ 2 / (2 * (β / (2 * ν1))) = γ ^ 2 * ν1 / β := by
    field_simp [hβ_pos.ne', hν_pos.ne']
  have hc2 : ηHat1 ^ 2 / (2 * (β / (2 * ν1))) = ηHat1 ^ 2 * ν1 / β := by
    field_simp [hβ_pos.ne', hν_pos.ne']
  have hc3 : β / (2 * ν1) / 2 + β / (2 * ν1) / 2 = β / (2 * ν1) := by ring
  rw [hc1] at he1
  rw [hc2] at he2
  have hmain :
      ⟪u, γ • w1 + η • wHat (m + 1) - ηHat1 • w0⟫_ℝ =
        γ * ν1 * ‖w1‖ ^ 2 + ηHat1 * θ1 * ‖w0‖ ^ 2 - (ηHat1 * ν1 + γ * θ1) * ⟪w1, w0⟫_ℝ -
          η * θ1 * ⟪wHat (m + 1), w0⟫_ℝ + η * ν1 * ⟪w1, wHat (m + 1)⟫_ℝ := by
    dsimp only [u]
    simp only [inner_sub_left, inner_sub_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm w0 w1,
      real_inner_comm w0 (wHat (m + 1))]
    ring
  rw [hyz, inner_add_right, inner_sub_right]
  have hneg : ⟪u, (-γ) • (w1 - wHat (m + 1))⟫_ℝ = -⟪u, γ • (w1 - wHat (m + 1))⟫_ℝ := by
    rw [neg_smul, inner_neg_right]
  rw [hneg] at he1
  dsimp only [u] at hmain he1 he2
  linarith

private lemma apegPotential_succ_le_of_L_zero {F : H → H} {T : H → Set H} {γ ρ : ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 xStar : H}
    (h : IsAPEGSeq F T γ (apegEta γ ρ) (apegEtaHat (apegEta γ ρ)) apegTheta apegNu
      x y z wHat wHatPrev0)
    (hF : LipschitzWith 0 F) (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hγ : 0 < γ) (hρ : 0 ≤ ρ) (m : ℕ) :
    apegPotential (apegA γ ρ) (apegB γ) (apegC γ ρ) apegT F x y z wHat wHatPrev0 xStar (m + 2) ≤
      apegPotential (apegA γ ρ) (apegB γ) (apegC γ ρ) apegT F x y z wHat wHatPrev0 xStar
        (m + 1) := by
  have hF_const : ∀ u v : H, F u = F v := fun u v ↦ by
    have hd := hF.dist_le_mul u v
    rw [NNReal.coe_zero, zero_mul, dist_le_zero] at hd
    exact hd
  have hw_eq : ∀ j : ℕ, apegW F x y wHat j = wHat j := fun j ↦ by
    rw [apegW_apply, hF_const (x j) (y j), add_sub_cancel_right]
  set η := apegEta γ ρ
  set ηHat1 := apegEtaHat η (m + 1)
  set ν1 := apegNu (m + 1)
  set θ1 := apegTheta (m + 1)
  set b1 := apegB γ (m + 1)
  set b2 := apegB γ (m + 2)
  set w0 := apegW F x y wHat m
  set w1 := apegW F x y wHat (m + 1)
  have hη_pos : 0 < η := apegEta_pos hγ hρ
  have hco_m : -ρ * ‖w1 - w0‖ ^ 2 ≤ ⟪w1 - w0, x (m + 1) - x m⟫_ℝ :=
    hco (h.w_mem hη_pos.ne' (m + 1)) (h.w_mem hη_pos.ne' m)
  have hz_diff : ⟪w1 - w0, z (m + 2) - z (m + 1)⟫_ℝ ≥ -(γ + ρ) * ‖w1 - w0‖ ^ 2 := by
    rw [h.z_succ (m + 1), h.z_succ m, ← hw_eq (m + 1), ← hw_eq m,
      show (x (m + 1) - γ • w1) - (x m - γ • w0) = (x (m + 1) - x m) - γ • (w1 - w0) by module,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linarith
  have hyz : y (m + 1) - z (m + 2) = (γ + η) • w1 - ηHat1 • w0 := by
    rw [apeg_y_sub_z_eq h hη_pos.ne' m, ← hw_eq (m + 1), ← hw_eq m]
    simp only [sub_self, smul_zero, sub_zero, add_zero]
    dsimp only [w0, w1, η, ηHat1]
    module
  have hcross : ⟪ν1 • w1 - θ1 • w0, y (m + 1) - z (m + 2)⟫_ℝ =
      (γ + η) * ν1 * ‖w1‖ ^ 2 + ηHat1 * θ1 * ‖w0‖ ^ 2 -
        (ηHat1 * ν1 + (γ + η) * θ1) * ⟪w1, w0⟫_ℝ := by
    rw [hyz]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm w0 w1]
    ring
  have hdiff := apegPotential_succ_diff_eq (xStar := xStar) h m
  rw [hw_eq m, hw_eq (m + 1), sub_self, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
    mul_zero, add_zero, sub_zero, ← hw_eq m, ← hw_eq (m + 1)] at hdiff
  have hpos_m3 : (m : ℝ) + 3 ≠ 0 := by positivity
  have hpos_m2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hsq1_nonneg : 0 ≤ b1 * γ * ‖w0 - w1‖ ^ 2 :=
    mul_nonneg (mul_nonneg (apegB_pos hγ (m + 1)).le hγ.le) (sq_nonneg _)
  have hsq2_nonneg :
      0 ≤ (3 * b1 * η / (4 * apegT (m + 1) * (apegT (m + 1) - 1))) *
        ‖(apegT (m + 1) - 1) • w0 - apegT (m + 1) • w1‖ ^ 2 := by
    have ht1 : 0 < apegT (m + 1) := apegT_pos (m + 1)
    have ht1s : 0 < apegT (m + 1) - 1 := apegT_sub_one_pos (m + 1)
    have hb1 : 0 < b1 := apegB_pos hγ (m + 1)
    exact mul_nonneg (div_pos (by positivity) (by positivity)).le (sq_nonneg _)
  have hnorm_w01 : ‖w1 - w0‖ ^ 2 = ‖w1‖ ^ 2 - 2 * ⟪w1, w0⟫_ℝ + ‖w0‖ ^ 2 := norm_sub_sq_real w1 w0
  have hnorm_01 : ‖w0 - w1‖ ^ 2 = ‖w0‖ ^ 2 - 2 * ⟪w1, w0⟫_ℝ + ‖w1‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hnorm_t : ‖(apegT (m + 1) - 1) • w0 - apegT (m + 1) • w1‖ ^ 2 =
      (apegT (m + 1) - 1) ^ 2 * ‖w0‖ ^ 2 -
        2 * (apegT (m + 1) - 1) * apegT (m + 1) * ⟪w1, w0⟫_ℝ +
        apegT (m + 1) ^ 2 * ‖w1‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_of_nonneg (apegT_sub_one_pos (m + 1)).le,
      Real.norm_of_nonneg (apegT_pos (m + 1)).le, real_inner_comm w0 w1]
    ring
  have h_id :
      apegA γ ρ (m + 1) * ‖w0‖ ^ 2 - apegA γ ρ (m + 2) * ‖w1‖ ^ 2 -
          b1 * (γ + ρ) * (‖w1‖ ^ 2 - 2 * ⟪w1, w0⟫_ℝ + ‖w0‖ ^ 2) +
          b2 * ((γ + η) * ν1 * ‖w1‖ ^ 2 + ηHat1 * θ1 * ‖w0‖ ^ 2 -
            (ηHat1 * ν1 + (γ + η) * θ1) * ⟪w1, w0⟫_ℝ) =
        b1 * γ * (‖w0‖ ^ 2 - 2 * ⟪w1, w0⟫_ℝ + ‖w1‖ ^ 2) +
          (3 * b1 * η / (4 * apegT (m + 1) * (apegT (m + 1) - 1))) *
            ((apegT (m + 1) - 1) ^ 2 * ‖w0‖ ^ 2 -
              2 * (apegT (m + 1) - 1) * apegT (m + 1) * ⟪w1, w0⟫_ℝ +
              apegT (m + 1) ^ 2 * ‖w1‖ ^ 2) := by
    have ht1 : apegT (m + 1) = (m : ℝ) + 3 := by rw [apegT_apply]; push_cast; ring
    have ht1s : apegT (m + 1) - 1 = (m : ℝ) + 2 := by rw [ht1]; ring
    rw [ht1s, ht1]
    simp only [b1, b2, η, ηHat1, ν1, θ1, apegA, apegB, apegEta_apply, apegEtaHat_eq,
      apegNu_eq, apegTheta_eq]
    push_cast
    have hpos_m4 : (m : ℝ) + 4 ≠ 0 := by positivity
    field_simp [hpos_m2, hpos_m3, hpos_m4]
    ring
  have h1 := mul_le_mul_of_nonneg_left hz_diff (apegB_pos hγ (m + 1)).le
  rw [hcross] at hdiff
  rw [hnorm_w01] at h1
  rw [hnorm_01] at hsq1_nonneg
  rw [hnorm_t] at hsq2_nonneg
  dsimp only [w0, w1, b1, b2, ν1, θ1, η, ηHat1] at hdiff h1 h_id hsq1_nonneg hsq2_nonneg
  linarith

private lemma apeg_cond4_eq {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 ≤ ρ) (m : ℕ) :
    apegC γ ρ (m + 1) - apegB γ (m + 1) * (γ / 2 +
      apegEtaHat (apegEta γ ρ) (m + 1) ^ 2 * apegNu (m + 1) /
        ((3 * γ + 2 * ρ) * apegTheta (m + 1)) +
      apegEtaHat (apegEta γ ρ) (m + 1) / 2) = 0 := by
  have hpos_m2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hpos_m3 : (m : ℝ) + 3 ≠ 0 := by positivity
  have hpos_m4 : (m : ℝ) + 4 ≠ 0 := by positivity
  have hβ_pos : 0 < 3 * γ + 2 * ρ := by linarith
  simp only [apegC, apegB, apegEtaHat_eq, apegEta_apply, apegNu_eq, apegTheta_eq]
  push_cast
  field_simp [hpos_m2, hpos_m3, hpos_m4, hβ_pos.ne']
  ring

private lemma apeg_cond2_eq (γ ρ : ℝ) (m : ℕ) :
    apegA γ ρ (m + 1) - apegB γ (m + 1) * (2 * γ + ρ +
      (3 * γ + 2 * ρ) * apegTheta (m + 1) / (2 * apegNu (m + 1)) -
      apegEtaHat (apegEta γ ρ) (m + 1) / 2) = 0 := by
  have hpos_m2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hpos_m3 : (m : ℝ) + 3 ≠ 0 := by positivity
  have hpos_m4 : (m : ℝ) + 4 ≠ 0 := by positivity
  simp only [apegA, apegB, apegEtaHat_eq, apegEta_apply, apegNu_eq, apegTheta_eq]
  push_cast
  field_simp [hpos_m2, hpos_m3, hpos_m4]
  ring

private lemma apeg_cond3_eq (γ ρ : ℝ) (m : ℕ) :
    apegB γ (m + 1) * ((apegEta γ ρ + 4 * γ) * apegNu (m + 1) / (4 * apegTheta (m + 1)) -
      2 * γ - ρ) - apegA γ ρ (m + 2) = 0 := by
  have hpos_m2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hpos_m3 : (m : ℝ) + 3 ≠ 0 := by positivity
  have hpos_m4 : (m : ℝ) + 4 ≠ 0 := by positivity
  simp only [apegA, apegB, apegEta_apply, apegNu_eq, apegTheta_eq]
  push_cast
  field_simp [hpos_m2, hpos_m3, hpos_m4]
  ring

private lemma apeg_cond5_nonneg {L γ ρ : ℝ} (hL : 0 < L) (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hparam : 16 * L ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) ≤ 1) (m : ℕ) :
    0 ≤ (apegB γ (m + 1) / (2 * apegTheta (m + 1))) *
      ((2 - 4 * L ^ 2 * apegEta γ ρ ^ 2 - 4 * (4 * L ^ 2) * γ ^ 2) * apegNu (m + 1) /
        (4 * L ^ 2 * apegEta γ ρ) - γ * apegTheta (m + 1)) -
      apegC γ ρ (m + 2) := by
  set η := apegEta γ ρ
  set M : ℝ := 4 * L ^ 2
  set ν1 := apegNu (m + 1)
  set θ1 := apegTheta (m + 1)
  set b1 := apegB γ (m + 1)
  set b2 := apegB γ (m + 2)
  have hη_pos : 0 < η := apegEta_pos hγ hρ
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hθ1_pos : 0 < θ1 := apegTheta_pos (m + 1)
  have hν1_pos : 0 < ν1 := apegNu_pos (m + 1)
  have hb2_pos : 0 < b2 := apegB_pos hγ (m + 2)
  have hb_rel : b2 * θ1 = b1 := apegB_succ_mul_theta γ (m + 1)
  have hpos_m4 : (m : ℝ) + 4 ≠ 0 := by positivity
  have hM_cond : M * (6 * η ^ 2 + 2 * γ * η + 4 * γ ^ 2) ≤ 2 := by
    have hid : M * (6 * η ^ 2 + 2 * γ * η + 4 * γ ^ 2) =
        2 * (16 * L ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ))) := by
      dsimp only [M, η]; rw [apegEta_apply]; ring
    linarith
  have hθ1_add_one : θ1 + 1 = 2 * ν1 := by
    dsimp only [θ1, ν1]; rw [apegTheta_eq, apegNu_eq]; push_cast
    field_simp [hpos_m4]; ring
  have hc_eq : apegC γ ρ (m + 2) = (b2 / 2) * (γ + 5 * η * ν1) := by
    dsimp only [b2, η, ν1]
    simp only [apegC, apegB, apegEta_apply, apegNu_eq]
    push_cast
    field_simp [hpos_m4]
    ring
  have hrew_c5 : (b1 / (2 * θ1)) *
      ((2 - M * η ^ 2 - 4 * M * γ ^ 2) * ν1 / (M * η) - γ * θ1) - apegC γ ρ (m + 2) =
      (b2 * ν1 / (2 * M * η)) * (2 - M * (6 * η ^ 2 + 2 * γ * η + 4 * γ ^ 2)) := by
    rw [hc_eq, ← hb_rel]
    have hlin : γ * θ1 + γ = 2 * γ * ν1 := by
      rw [show γ * θ1 + γ = γ * (θ1 + 1) by ring, hθ1_add_one]; ring
    rw [← sub_eq_zero]
    have hcalc : (b2 * θ1 / (2 * θ1)) *
        ((2 - M * η ^ 2 - 4 * M * γ ^ 2) * ν1 / (M * η) - γ * θ1) -
        (b2 / 2) * (γ + 5 * η * ν1) =
        (b2 / 2) * ((2 - M * η ^ 2 - 4 * M * γ ^ 2) * ν1 / (M * η) -
          (γ * θ1 + γ + 5 * η * ν1)) := by
      field_simp [hθ1_pos.ne', hM_pos.ne', hη_pos.ne']; ring
    rw [hcalc, hlin]
    field_simp [hM_pos.ne', hη_pos.ne']
    ring
  rw [hrew_c5]
  exact mul_nonneg (div_pos (mul_pos hb2_pos hν1_pos) (by positivity)).le (by linarith)

private lemma apeg_lip_ineq {F : H → H} {T : H → Set H} {L : ℝ≥0} {γ ρ : ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 : H}
    (h : IsAPEGSeq F T γ (apegEta γ ρ) (apegEtaHat (apegEta γ ρ)) apegTheta apegNu
      x y z wHat wHatPrev0)
    (hF : LipschitzWith L F) (hL : 0 < (L : ℝ)) (hγ : 0 < γ) (hρ : 0 ≤ ρ) (m : ℕ) :
    let η := apegEta γ ρ
    let ηHat1 := apegEtaHat η (m + 1)
    let w0 := apegW F x y wHat m
    let w1 := apegW F x y wHat (m + 1)
    let M : ℝ := 4 * (L : ℝ) ^ 2
    ‖w1 - wHat (m + 1)‖ ^ 2 + ‖w1‖ ^ 2 + (1 - M * η ^ 2) * ‖wHat (m + 1)‖ ^ 2 -
        2 * (1 - M * η * ηHat1) * ⟪w1, wHat (m + 1)⟫_ℝ -
        2 * M * η * ηHat1 * ⟪wHat (m + 1), w1 - w0⟫_ℝ - M * ηHat1 ^ 2 * ‖w0‖ ^ 2 -
        M * ηHat1 ^ 2 * ‖w0 - wHat m‖ ^ 2 ≤ 0 := by
  intro η ηHat1 w0 w1 M
  have hη_pos : 0 < η := apegEta_pos hγ hρ
  have hηHat1_pos : 0 < ηHat1 := by
    dsimp only [ηHat1]
    rw [apegEtaHat_apply]
    exact div_pos (mul_pos (apegT_sub_one_pos _) hη_pos) (apegT_pos _)
  have hF_bound : ‖w1 - wHat (m + 1)‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖x (m + 1) - y (m + 1)‖ ^ 2 := by
    have hdiff : w1 - wHat (m + 1) = F (x (m + 1)) - F (y (m + 1)) := by
      dsimp only [w1]; rw [apegW_apply]; abel
    have hdist : ‖F (x (m + 1)) - F (y (m + 1))‖ ≤ (L : ℝ) * ‖x (m + 1) - y (m + 1)‖ := by
      simpa [dist_eq_norm] using hF.dist_le_mul (x (m + 1)) (y (m + 1))
    rw [hdiff]
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _))).mpr hdist
    linarith [show ((L : ℝ) * ‖x (m + 1) - y (m + 1)‖) ^ 2 =
      (L : ℝ) ^ 2 * ‖x (m + 1) - y (m + 1)‖ ^ 2 by ring]
  have hxy_eq : x (m + 1) - y (m + 1) = -(η • wHat (m + 1) - ηHat1 • w0) -
      ηHat1 • (w0 - wHat m) := by
    have hw := congrArg (η • ·) (h.wHat_eq (m + 1))
    rw [smul_inv_smul₀ hη_pos.ne', apegPrev_succ] at hw
    rw [show x (m + 1) - y (m + 1) = -(y (m + 1) - x (m + 1)) by abel,
      show y (m + 1) - x (m + 1) = η • wHat (m + 1) - ηHat1 • wHat m by rw [hw]; abel]
    module
  have hyoung_lip : ‖x (m + 1) - y (m + 1)‖ ^ 2 ≤
      2 * ‖η • wHat (m + 1) - ηHat1 • w0‖ ^ 2 + 2 * ηHat1 ^ 2 * ‖w0 - wHat m‖ ^ 2 := by
    have hsq : 0 ≤ ‖-(η • wHat (m + 1) - ηHat1 • w0) + ηHat1 • (w0 - wHat m)‖ ^ 2 := sq_nonneg _
    have hexp1 : ‖-(η • wHat (m + 1) - ηHat1 • w0) - ηHat1 • (w0 - wHat m)‖ ^ 2 =
        ‖η • wHat (m + 1) - ηHat1 • w0‖ ^ 2 + 2 * ⟪η • wHat (m + 1) - ηHat1 • w0,
          ηHat1 • (w0 - wHat m)⟫_ℝ + ‖ηHat1 • (w0 - wHat m)‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_neg_left, norm_neg]; ring
    have hexp2 : ‖-(η • wHat (m + 1) - ηHat1 • w0) + ηHat1 • (w0 - wHat m)‖ ^ 2 =
        ‖η • wHat (m + 1) - ηHat1 • w0‖ ^ 2 - 2 * ⟪η • wHat (m + 1) - ηHat1 • w0,
          ηHat1 • (w0 - wHat m)⟫_ℝ + ‖ηHat1 • (w0 - wHat m)‖ ^ 2 := by
      rw [norm_add_sq_real, inner_neg_left, norm_neg]; ring
    have hnorm_s : ‖ηHat1 • (w0 - wHat m)‖ ^ 2 = ηHat1 ^ 2 * ‖w0 - wHat m‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hηHat1_pos.le, mul_pow]
    rw [hxy_eq, hexp1]
    rw [hexp2] at hsq
    linarith
  have h2F := mul_le_mul_of_nonneg_left hF_bound (by norm_num : (0 : ℝ) ≤ 2)
  have hL2 := mul_le_mul_of_nonneg_left hyoung_lip (by positivity : 0 ≤ 2 * (L : ℝ) ^ 2)
  have hnorm_wdiff : ‖w1 - wHat (m + 1)‖ ^ 2 =
      ‖w1‖ ^ 2 - 2 * ⟪w1, wHat (m + 1)⟫_ℝ + ‖wHat (m + 1)‖ ^ 2 := norm_sub_sq_real _ _
  have hnorm_eta : ‖η • wHat (m + 1) - ηHat1 • w0‖ ^ 2 =
      η ^ 2 * ‖wHat (m + 1)‖ ^ 2 - 2 * η * ηHat1 * ⟪wHat (m + 1), w0⟫_ℝ +
        ηHat1 ^ 2 * ‖w0‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_of_nonneg hη_pos.le, Real.norm_of_nonneg hηHat1_pos.le]
    ring
  have hsplit_inner : ⟪wHat (m + 1), w0⟫_ℝ =
      ⟪w1, wHat (m + 1)⟫_ℝ - ⟪wHat (m + 1), w1 - w0⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm w1 (wHat (m + 1))]; ring
  have h2_split : 2 * ‖w1 - wHat (m + 1)‖ ^ 2 =
      ‖w1 - wHat (m + 1)‖ ^ 2 + (‖w1‖ ^ 2 - 2 * ⟪w1, wHat (m + 1)⟫_ℝ + ‖wHat (m + 1)‖ ^ 2) := by
    rw [← hnorm_wdiff]; ring
  rw [hnorm_eta, hsplit_inner] at hL2
  dsimp only [M]
  linarith

private lemma apegPotential_succ_le_of_L_pos {F : H → H} {T : H → Set H} {L : ℝ≥0} {γ ρ : ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 xStar : H}
    (h : IsAPEGSeq F T γ (apegEta γ ρ) (apegEtaHat (apegEta γ ρ)) apegTheta apegNu
      x y z wHat wHatPrev0)
    (hF : LipschitzWith L F) (hL : 0 < (L : ℝ))
    (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T)) (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hparam : 16 * (L : ℝ) ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) ≤ 1) (m : ℕ) :
    apegPotential (apegA γ ρ) (apegB γ) (apegC γ ρ) apegT F x y z wHat wHatPrev0 xStar (m + 2) ≤
      apegPotential (apegA γ ρ) (apegB γ) (apegC γ ρ) apegT F x y z wHat wHatPrev0 xStar
        (m + 1) := by
  set η := apegEta γ ρ
  set ηHat1 := apegEtaHat η (m + 1)
  set ν1 := apegNu (m + 1)
  set θ1 := apegTheta (m + 1)
  set β := 3 * γ + 2 * ρ
  set b1 := apegB γ (m + 1)
  set b2 := apegB γ (m + 2)
  set w0 := apegW F x y wHat m
  set w1 := apegW F x y wHat (m + 1)
  set M : ℝ := 4 * (L : ℝ) ^ 2
  have hη_pos : 0 < η := apegEta_pos hγ hρ
  have hηHat1_pos : 0 < ηHat1 := by
    dsimp only [ηHat1]
    rw [apegEtaHat_apply]
    exact div_pos (mul_pos (apegT_sub_one_pos _) hη_pos) (apegT_pos _)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hb1_pos : 0 < b1 := apegB_pos hγ (m + 1)
  have hθ1_pos : 0 < θ1 := apegTheta_pos (m + 1)
  have hν1_pos : 0 < ν1 := apegNu_pos (m + 1)
  have hb_rel : b2 * θ1 = b1 := apegB_succ_mul_theta γ (m + 1)
  have hlip_scaled :
      (b1 / (2 * M * ηHat1)) *
          (‖w1 - wHat (m + 1)‖ ^ 2 + ‖w1‖ ^ 2 + (1 - M * η ^ 2) * ‖wHat (m + 1)‖ ^ 2 -
            2 * (1 - M * η * ηHat1) * ⟪w1, wHat (m + 1)⟫_ℝ -
            2 * M * η * ηHat1 * ⟪wHat (m + 1), w1 - w0⟫_ℝ - M * ηHat1 ^ 2 * ‖w0‖ ^ 2 -
            M * ηHat1 ^ 2 * ‖w0 - wHat m‖ ^ 2) ≤ 0 := by
    simpa only [mul_zero] using mul_le_mul_of_nonneg_left
      (apeg_lip_ineq h hF hL hγ hρ m) (div_pos hb1_pos (by positivity : 0 < 2 * M * ηHat1)).le
  have hdiff := apegPotential_succ_diff_eq (xStar := xStar) h m
  have hz_ineq := mul_le_mul_of_nonneg_left (apeg_z_diff_lower h hco hγ hρ m) hb1_pos.le
  have hcross_ineq := mul_le_mul_of_nonneg_left (apeg_cross_lower h hγ hρ m)
    (apegB_pos hγ (m + 2)).le
  have hc5_term : 0 ≤ ((b1 / (2 * θ1)) * ((2 - M * η ^ 2 - 4 * M * γ ^ 2) * ν1 / (M * η) -
      γ * θ1) - apegC γ ρ (m + 2)) * ‖w1 - wHat (m + 1)‖ ^ 2 :=
    mul_nonneg (apeg_cond5_nonneg hL hγ hρ hparam m) (sq_nonneg _)
  have hcomb_eq :
      (apegA γ ρ (m + 1) * ‖w0‖ ^ 2 - apegA γ ρ (m + 2) * ‖w1‖ ^ 2 +
          apegC γ ρ (m + 1) * ‖w0 - wHat m‖ ^ 2 - apegC γ ρ (m + 2) * ‖w1 - wHat (m + 1)‖ ^ 2) +
        b1 * (-(2 * γ + ρ) * ‖w1 - w0‖ ^ 2 - (γ / 2) * ‖w1 - wHat (m + 1)‖ ^ 2 -
          (γ / 2) * ‖w0 - wHat m‖ ^ 2) +
        b2 * (γ * ν1 * ‖w1‖ ^ 2 + ηHat1 * θ1 * ‖w0‖ ^ 2 - (ηHat1 * ν1 + γ * θ1) * ⟪w1, w0⟫_ℝ -
          η * θ1 * ⟪wHat (m + 1), w0⟫_ℝ + η * ν1 * ⟪w1, wHat (m + 1)⟫_ℝ -
          (β / (2 * ν1)) * ‖ν1 • w1 - θ1 • w0‖ ^ 2 -
          (γ ^ 2 * ν1 / β) * ‖w1 - wHat (m + 1)‖ ^ 2 -
          (ηHat1 ^ 2 * ν1 / β) * ‖w0 - wHat m‖ ^ 2) +
        (b1 / (2 * M * ηHat1)) * (‖w1 - wHat (m + 1)‖ ^ 2 + ‖w1‖ ^ 2 +
          (1 - M * η ^ 2) * ‖wHat (m + 1)‖ ^ 2 -
          2 * (1 - M * η * ηHat1) * ⟪w1, wHat (m + 1)⟫_ℝ -
          2 * M * η * ηHat1 * ⟪wHat (m + 1), w1 - w0⟫_ℝ - M * ηHat1 ^ 2 * ‖w0‖ ^ 2 -
          M * ηHat1 ^ 2 * ‖w0 - wHat m‖ ^ 2) =
      ((b1 / (2 * θ1)) * ((2 - M * η ^ 2 - 4 * M * γ ^ 2) * ν1 / (M * η) - γ * θ1) -
        apegC γ ρ (m + 2)) * ‖w1 - wHat (m + 1)‖ ^ 2 := by
    have hnorm_w_diff_sq : ‖w1 - wHat (m + 1)‖ ^ 2 =
        ‖w1‖ ^ 2 - 2 * ⟪w1, wHat (m + 1)⟫_ℝ + ‖wHat (m + 1)‖ ^ 2 := norm_sub_sq_real _ _
    have hnorm_w_diff_sum : ‖w1 - w0‖ ^ 2 = ‖w1‖ ^ 2 - 2 * ⟪w1, w0⟫_ℝ + ‖w0‖ ^ 2 :=
      norm_sub_sq_real _ _
    have hnorm_nuth_sq : ‖ν1 • w1 - θ1 • w0‖ ^ 2 =
        ν1 ^ 2 * ‖w1‖ ^ 2 - 2 * ν1 * θ1 * ⟪w1, w0⟫_ℝ + θ1 ^ 2 * ‖w0‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
        Real.norm_of_nonneg hν1_pos.le, Real.norm_of_nonneg hθ1_pos.le]
      ring
    have hinner_split2 : ⟪wHat (m + 1), w1 - w0⟫_ℝ =
        ⟪w1, wHat (m + 1)⟫_ℝ - ⟪wHat (m + 1), w0⟫_ℝ := by
      rw [inner_sub_right, real_inner_comm (wHat (m + 1)) w1]
    have hpos_m2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hpos_m3 : (m : ℝ) + 3 ≠ 0 := by positivity
    have hpos_m4 : (m : ℝ) + 4 ≠ 0 := by positivity
    have hhat_rel : ηHat1 = η * θ1 / ν1 := by
      simp only [ηHat1, θ1, ν1, apegEtaHat_eq, apegTheta_eq, apegNu_eq]
      push_cast
      field_simp [hpos_m2, hpos_m3, hpos_m4]
    have hβ_rel : β = η / 2 := by
      dsimp only [β, η]; rw [apegEta_apply]; ring
    have hη_eq : η = 2 * (3 * γ + 2 * ρ) := apegEta_apply γ ρ
    have hstep_alg :
        (apegA γ ρ (m + 1) - b1 * (2 * γ + ρ + β * θ1 / (2 * ν1) - ηHat1 / 2)) * ‖w0‖ ^ 2 +
          (apegC γ ρ (m + 1) - b1 * (γ / 2 + ηHat1 ^ 2 * ν1 / (β * θ1) + ηHat1 / 2)) *
            ‖w0 - wHat m‖ ^ 2 +
          (b1 * ((η + 4 * γ) * ν1 / (4 * θ1) - 2 * γ - ρ) - apegA γ ρ (m + 2)) * ‖w1‖ ^ 2 =
        0 := by
      rw [apeg_cond2_eq γ ρ m, apeg_cond4_eq hγ hρ m, apeg_cond3_eq γ ρ m]; ring
    rw [← sub_eq_zero, ← hstep_alg, hnorm_w_diff_sum, hnorm_nuth_sq, hinner_split2,
      hnorm_w_diff_sq, ← hb_rel, hhat_rel, hβ_rel, hη_eq]
    field_simp [hM_pos.ne', hη_pos.ne', hθ1_pos.ne', hν1_pos.ne']
    ring
  have hstep := add_le_add (add_le_add hz_ineq hcross_ineq) hlip_scaled
  dsimp only [w0, w1, b1, b2, ν1, θ1, η, ηHat1, β] at hcomb_eq hc5_term hlip_scaled hstep
  linarith

private lemma apegPotential_le_init {F : H → H} {T : H → Set H} {L : ℝ≥0} {γ ρ : ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 xStar : H}
    (h : IsAPEGSeq F T γ (apegEta γ ρ) (apegEtaHat (apegEta γ ρ)) apegTheta apegNu
      x y z wHat wHatPrev0)
    (hF : LipschitzWith L F) (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T))
    (hγ : 0 < γ) (hρ : 0 ≤ ρ)
    (hparam : 16 * (L : ℝ) ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) ≤ 1)
    (k : ℕ) :
    apegPotential (apegA γ ρ) (apegB γ) (apegC γ ρ) apegT F x y z wHat wHatPrev0 xStar (k + 1) ≤
      apegPotential (apegA γ ρ) (apegB γ) (apegC γ ρ) apegT F x y z wHat wHatPrev0 xStar 0 := by
  induction k with
  | zero => exact apegPotential_zero_sub_one h hγ hρ
  | succ m ih =>
    refine le_trans ?_ ih
    rcases eq_or_lt_of_le (L.coe_nonneg) with hL0 | hL_pos
    · have hF0 : LipschitzWith 0 F :=
        LipschitzWith.of_dist_le_mul fun u v ↦ by simpa [← hL0] using hF.dist_le_mul u v
      exact apegPotential_succ_le_of_L_zero h hF0 hco hγ hρ m
    · exact apegPotential_succ_le_of_L_pos h hF hL_pos hco hγ hρ hparam m

/-- **APEG convergence rate**: under $\rho$-co-hypomonotonicity of $F + T$ ($\rho \ge 0$),
$L$-Lipschitz continuity of $F$, a solution $x^\star \in \mathrm{zer}(F + T)$, and step-size
parameter $\gamma > 0$ satisfying
$16 L^2 [3(3\gamma + 2\rho)^2 + \gamma(2\gamma + \rho)] \le 1$, any APEG sequence satisfies
$w^k \in (F + T)(x^k)$ and
$$\|w^k\|^2 \le \frac{4\|x^0 - x^\star\|^2 + 8\gamma(5\gamma + 2\rho)\|w^0\|^2}
{\gamma^2(k+2)(k+4)}$$
for all $k \in \mathbb{N}$. -/
theorem apeg_convergence {F : H → H} {T : H → Set H} {L : ℝ≥0} {γ ρ : ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 xStar : H}
    (hF : LipschitzWith L F) (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T)) (hρ : 0 ≤ ρ)
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T)) (hγ : 0 < γ)
    (hparam : 16 * (L : ℝ) ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) ≤ 1)
    (hseq : IsAPEGSeq F T γ (apegEta γ ρ) (apegEtaHat (apegEta γ ρ)) apegTheta apegNu
      x y z wHat wHatPrev0) :
    ∀ k : ℕ,
      apegW F x y wHat k ∈ opAdd (ofFun F) T (x k) ∧
      ‖apegW F x y wHat k‖ ^ 2 ≤
        (4 * ‖x 0 - xStar‖ ^ 2 + 8 * γ * (5 * γ + 2 * ρ) * ‖apegW F x y wHat 0‖ ^ 2) /
          (γ ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 4)) := by
  intro k
  refine ⟨hseq.w_mem (apegEta_pos hγ hρ).ne' k, ?_⟩
  have hlb := apegPotential_lower_bound_succ hseq hco hxStar hγ hρ k
  have hle := apegPotential_le_init (xStar := xStar) hseq hF hco hγ hρ hparam k
  have h0 := apegPotential_zero_eq (xStar := xStar) hseq hγ hρ
  have hcomb :
      γ ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 4) / 4 * ‖apegW F x y wHat k‖ ^ 2 ≤
        ‖x 0 - xStar‖ ^ 2 + 2 * γ * (5 * γ + 2 * ρ) * ‖apegW F x y wHat 0‖ ^ 2 :=
    hlb.trans (hle.trans_eq h0)
  have hden : 0 < γ ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 4) := by positivity
  rw [le_div_iff₀ hden]
  linarith

/-- Forward-backward residual convergence rate for APEG when $J_{\eta T}$ is single-valued and
nonexpansive:
$$\|\mathcal{G}_\eta(x^k)\|^2 \le
\frac{4\|x^0 - x^\star\|^2 + 8\gamma(5\gamma + 2\rho)\|w^0\|^2}{\gamma^2(k+2)(k+4)}$$
for all $k \in \mathbb{N}$. -/
theorem apeg_convergence_fbResidual {F J : H → H} {T : H → Set H} {L : ℝ≥0} {γ ρ : ℝ}
    {x y z wHat : ℕ → H} {wHatPrev0 xStar : H}
    (hF : LipschitzWith L F) (hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T)) (hρ : 0 ≤ ρ)
    (hxStar : xStar ∈ zeroSet (opAdd (ofFun F) T)) (hγ : 0 < γ)
    (hparam : 16 * (L : ℝ) ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) ≤ 1)
    (hseq : IsAPEGSeq F T γ (apegEta γ ρ) (apegEtaHat (apegEta γ ρ)) apegTheta apegNu
      x y z wHat wHatPrev0)
    (hJ : HasSingleValuedResolvent T (apegEta γ ρ) J) (hJ_lip : LipschitzWith 1 J) :
    ∀ k : ℕ,
      ‖fbResidual F J (apegEta γ ρ) (x k)‖ ^ 2 ≤
        (4 * ‖x 0 - xStar‖ ^ 2 + 8 * γ * (5 * γ + 2 * ρ) * ‖apegW F x y wHat 0‖ ^ 2) /
          (γ ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 4)) := by
  intro k
  obtain ⟨hw_mem, hw_bound⟩ := apeg_convergence hF hco hρ hxStar hγ hparam hseq k
  have hfb := norm_fbResidual_le_norm_of_mem (apegEta_pos hγ hρ) hJ hJ_lip hw_mem
  have hfb_sq : ‖fbResidual F J (apegEta γ ρ) (x k)‖ ^ 2 ≤ ‖apegW F x y wHat k‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hfb
  exact hfb_sq.trans hw_bound

end Convergence

/-! ### Concrete Non-Degenerate Intended-Domain Witness -/

section Witnesses

/-- Non-degenerate planar spiral witness instantiating APEG convergence on
`EuclideanSpace ℝ (Fin 2)` with $F = S_{-1/20, 1}$, $T \equiv \{0\}$, $J = \mathrm{id}$,
$x^\star = 0$, and $x^0 = (1, 0) \ne 0$: $F + T$ is non-monotone and $\rho$-co-hypomonotone
with $8\sqrt{3} L \rho < 1$, $\bar{\gamma}(L, \rho) > 0$, and `apegIter` satisfies both $O(1/k)$
last-iterate bounds. -/
theorem exists_nontrivial_apeg_convergence_witness :
    ∃ (F J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (L : ℝ≥0) (ρ γ : ℝ)
      (x y z wHat : ℕ → EuclideanSpace ℝ (Fin 2))
      (wHatPrev0 xStar : EuclideanSpace ℝ (Fin 2)),
      LipschitzWith L F ∧
      0 < (L : ℝ) ∧
      0 < ρ ∧
      8 * Real.sqrt 3 * (L : ℝ) * ρ < 1 ∧
      0 < apegGammaBar (L : ℝ) ρ ∧
      0 < γ ∧
      γ ≤ apegGammaBar (L : ℝ) ρ ∧
      16 * (L : ℝ) ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) ≤ 1 ∧
      IsSetCohypomonotone ρ (opAdd (ofFun F) T) ∧
      ¬ IsSetMonotone (opAdd (ofFun F) T) ∧
      xStar ∈ zeroSet (opAdd (ofFun F) T) ∧
      HasSingleValuedResolvent T (apegEta γ ρ) J ∧
      LipschitzWith 1 J ∧
      x 0 ≠ xStar ∧
      apegW F x y wHat 0 ≠ 0 ∧
      IsAPEGSeq F T γ (apegEta γ ρ) (apegEtaHat (apegEta γ ρ)) apegTheta apegNu
        x y z wHat wHatPrev0 ∧
      (∀ k : ℕ,
        apegW F x y wHat k ∈ opAdd (ofFun F) T (x k) ∧
        ‖apegW F x y wHat k‖ ^ 2 ≤
          (4 * ‖x 0 - xStar‖ ^ 2 + 8 * γ * (5 * γ + 2 * ρ) * ‖apegW F x y wHat 0‖ ^ 2) /
            (γ ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 4))) ∧
      (∀ k : ℕ,
        ‖fbResidual F J (apegEta γ ρ) (x k)‖ ^ 2 ≤
          (4 * ‖x 0 - xStar‖ ^ 2 + 8 * γ * (5 * γ + 2 * ρ) * ‖apegW F x y wHat 0‖ ^ 2) /
            (γ ^ 2 * ((k : ℝ) + 2) * ((k : ℝ) + 4))) := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := planarSpiralOp (-1 / 20) 1
  let T : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ {0}
  let J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let L : ℝ≥0 := ⟨Real.sqrt ((-1 / 20 : ℝ) ^ 2 + 1 ^ 2), Real.sqrt_nonneg _⟩
  let ρ : ℝ := -(-1 / 20 : ℝ) / ((-1 / 20 : ℝ) ^ 2 + 1 ^ 2)
  let γ : ℝ := apegGammaBar (L : ℝ) ρ
  let η : ℝ := apegEta γ ρ
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let s := apegIter F J γ η (apegEtaHat η) apegTheta apegNu x₀ 0
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (s k).1
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (s k).2.1
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (s k).2.2.1
  let wHat : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (s k).2.2.2
  let wHatPrev0 : EuclideanSpace ℝ (Fin 2) := (η / apegEtaHat η 0) • (F x₀ + 0)
  have hF_lip : LipschitzWith L F := lipschitzWith_planarSpiralOp (-1 / 20) 1
  have hL_pos : 0 < (L : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; norm_num
  have hL_sq : (L : ℝ) ^ 2 = 401 / 400 := by
    change Real.sqrt ((-1 / 20 : ℝ) ^ 2 + 1 ^ 2) ^ 2 = 401 / 400
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hcond : 8 * Real.sqrt 3 * (L : ℝ) * ρ < 1 := by
    have hsq : (8 * Real.sqrt 3 * (L : ℝ) * ρ) ^ 2 < 1 ^ 2 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hρ_val : ρ = 20 / 401 := by dsimp only [ρ]; norm_num
      have hpow : (8 * Real.sqrt 3 * (L : ℝ) * ρ) ^ 2 =
          64 * Real.sqrt 3 ^ 2 * (L : ℝ) ^ 2 * ρ ^ 2 := by ring
      rw [hpow, h3, hL_sq, hρ_val]
      norm_num
    exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp hsq
  have hgbar_pos : 0 < apegGammaBar (L : ℝ) ρ := apegGammaBar_pos hL_pos hρ_pos.le hcond
  have hγ_pos : 0 < γ := hgbar_pos
  have hparam : 16 * (L : ℝ) ^ 2 * (3 * (3 * γ + 2 * ρ) ^ 2 + γ * (2 * γ + ρ)) ≤ 1 :=
    apeg_param_cond_of_le_apegGammaBar hL_pos hρ_pos.le hcond hγ_pos le_rfl
  have hopAdd_eq : opAdd (ofFun F) T = ofFun F := by
    funext u; ext v
    simp only [mem_opAdd_iff, mem_ofFun_iff, T, Set.mem_singleton_iff]
    exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ by rw [← hab, ha, hb, add_zero],
      fun hv ↦ ⟨F u, rfl, 0, rfl, by rw [add_zero, hv]⟩⟩
  have hco : IsSetCohypomonotone ρ (opAdd (ofFun F) T) := by
    rw [hopAdd_eq]
    exact isSetCohypomonotone_planarSpiralOp (a := -1 / 20) (b := 1) (by norm_num)
  have hnot_mono : ¬ IsSetMonotone (opAdd (ofFun F) T) := by
    rw [hopAdd_eq]
    exact not_isSetMonotone_planarSpiralOp (b := 1) (by norm_num)
  have hxStar : (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet (opAdd (ofFun F) T) := by
    rw [hopAdd_eq, mem_zeroSet_iff, mem_ofFun_iff]
    exact (planarSpiralOp_zero (-1 / 20) 1).symm
  have hJ_sv : HasSingleValuedResolvent T (apegEta γ ρ) J := by
    intro u; ext v
    rw [mem_setResolvent_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨a, ha, hsum⟩ ↦ by
        dsimp only [T] at ha; rw [Set.mem_singleton_iff] at ha
        rw [ha, smul_zero, add_zero] at hsum; exact hsum,
      fun hv ↦ ⟨0, rfl, by rw [hv, smul_zero, add_zero]; rfl⟩⟩
  have hη_pos : 0 < η := apegEta_pos hγ_pos hρ_pos.le
  have hηHat0_ne : apegEtaHat η 0 ≠ 0 := apegEtaHat_ne_zero hη_pos.ne' 0
  have hseq : IsAPEGSeq F T γ η (apegEtaHat η) apegTheta apegNu x y z wHat wHatPrev0 :=
    isAPEGSeq_apegIter_of_hasSingleValuedResolvent hJ_sv hη_pos.ne' hηHat0_ne
      (Set.mem_singleton (0 : EuclideanSpace ℝ (Fin 2)))
  have h0_eq : s 0 = (x₀, x₀, x₀, F x₀ + 0) :=
    apegIter_zero_eq hη_pos.ne' hηHat0_ne (by simp [J] : J (x₀ + η • 0) = x₀)
  have hx0_ne : x 0 ≠ 0 := by
    intro h0
    have h0' : x₀ = 0 := by simpa [x, h0_eq] using h0
    have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0'
    change (1 : ℝ) = 0 at hcoord
    norm_num at hcoord
  have hw0_ne : apegW F x y wHat 0 ≠ 0 := by
    rw [hseq.wHat_zero_eq_w_zero]
    intro h0
    have h0' : F x₀ = 0 := by simpa [wHat, h0_eq] using h0
    have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h0'
    rw [planarSpiralOp_apply_one] at hcoord
    change (1 : ℝ) * 1 + (-1 / 20 : ℝ) * 0 = 0 at hcoord
    norm_num at hcoord
  exact ⟨F, J, T, L, ρ, γ, x, y, z, wHat, wHatPrev0, 0, hF_lip, hL_pos, hρ_pos, hcond,
    hgbar_pos, hγ_pos, le_rfl, hparam, hco, hnot_mono, hxStar, hJ_sv, LipschitzWith.id,
    hx0_ne, hw0_ne, hseq,
    apeg_convergence hF_lip hco hρ_pos.le hxStar hγ_pos hparam hseq,
    apeg_convergence_fbResidual hF_lip hco hρ_pos.le hxStar hγ_pos hparam hseq hJ_sv
      LipschitzWith.id⟩

end Witnesses

end Papers.arxiv_2302_04099
