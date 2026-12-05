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

public import Papers.arxiv_2309_16350.IntrinsicTaylorPart1

/-!
# Characterization of Global Intrinsic Hölder Spaces and Taylor Theorem (`th:main`)

Proof of the commutator identity $[Z_i, Y] u = \partial_{x_i} u$ for $\alpha > 1 + \vartheta$
(Section 4.2), Theorem 2.6 (`th:main`: higher-order mixed-derivative characterization
`intrinsicHolder_characterization` and intrinsic Taylor approximation `intrinsicTaylor_bound`), and
Remark 2.7 (`rcaa`: `intrinsicTaylor_bound_le_min`) from `arXiv:2309.16350v1` under standard Lean
axioms.

## Source correspondence

* `ManfrediniPagliaraniPolidoro_arxiv.tex` (`arXiv:2309.16350v1`):
  - Section 4.2 (`\eqref{eq:comm_equal_deriv_x}`–`\eqref{eq-boxes-9}`): `XiDeriv_eq_commutator`,
    `part1At_of_inIntrinsicHolder`.
  - Section 2.2, Theorem `th:main` (`\eqref{eq:maintheorem_part1_global}`,
    `\eqref{eq:estim_tay_n}`): `intrinsicHolder_characterization`, `intrinsicTaylor_bound`.
  - Section 2.2, Remark `rcaa`: `intrinsicTaylor_bound_le_min`.
-/

public section
noncomputable section

open Finset Filter Set KineticTransport.GalileanGroup
open scoped Topology

namespace Papers.arxiv_2309_16350

variable {d : ℕ}

/-! ### 1. Section 4.2 Helpers: Directional Velocity Powers and Sum Rearrangements -/

private lemma one_le_multiNorm_of_ne {γ : Fin d → ℕ} (hγ : γ ≠ 0) :
    (1 : ℝ) ≤ (multiNorm γ : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m, γ m ≠ 0 := by by_contra ha; push Not at ha; exact hγ (funext ha)
  exact_mod_cast (by
    rw [multiNorm_apply]
    exact (Nat.one_le_iff_ne_zero.mpr hm).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)))

private lemma sum_Icc1_eq_sub_zero {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ) :
    ∑ j ∈ (Finset.range n).filter (fun j ↦ 1 ≤ j), f j =
      (∑ j ∈ Finset.range n, f j) - f 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Finset.sum_range_succ', show (Finset.range (m + 1)).filter (fun j ↦ 1 ≤ j) =
      (Finset.range m).image Nat.succ from by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j - 1, by omega, by omega⟩, fun ⟨k, hk, h2⟩ ↦ ⟨by omega, by omega⟩⟩,
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h), add_sub_cancel_right]

private lemma ceil_decomp_sec4 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Nat.ceil (a / b) = (Nat.ceil (a / b) - 1) + 1 ∧
      0 < a - b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ) ∧
      a - b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ) ≤ b ∧
      b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ) +
        (a - b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ)) = a := by
  have hceil_pos : 1 ≤ Nat.ceil (a / b) := Nat.ceil_pos.mpr (div_pos ha hb)
  have hceil_eq : Nat.ceil (a / b) = (Nat.ceil (a / b) - 1) + 1 := by omega
  have h0 : 0 < a - b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ) := by
    have := (lt_div_iff₀ hb).mp
      (Nat.lt_ceil.mp (by omega : Nat.ceil (a / b) - 1 < Nat.ceil (a / b)))
    linarith
  have hle : a - b * ((Nat.ceil (a / b) - 1 : ℕ) : ℝ) ≤ b := by
    have h2 := (div_le_iff₀ hb).mp (hceil_eq ▸ Nat.le_ceil (a / b))
    push_cast at h2; linarith
  exact ⟨hceil_eq, h0, hle, by ring⟩

private lemma lt_ceil_pred_of_lt {a : ℝ} {k : ℕ} (hk : (k : ℝ) < a) : k ≤ Nat.ceil a - 1 := by
  have hpos : 1 ≤ Nat.ceil a := Nat.ceil_pos.mpr (lt_of_le_of_lt (Nat.cast_nonneg k) hk)
  have hlt : k < Nat.ceil a := by
    by_contra hle; push Not at hle
    have := Nat.le_ceil a; have : (Nat.ceil a : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hle; linarith
  omega

private lemma inv_fac_le_one (n : ℕ) : (1 / (n.factorial : ℝ)) ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n))
    (by positivity)

private lemma abs_sub_taylorY_sec4 {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ a u) (z : PhaseSpace d) (τ : ℝ) :
    |u (expY τ z) - ∑ j ∈ Finset.range (Nat.ceil (a / θ)),
        (τ ^ j / (j.factorial : ℝ)) * iterYDeriv j u z| ≤
      intrinsicHolderSeminorm θ a u * |τ| ^ (a / θ) := by
  obtain ⟨hceil_eq, hγ0, hγθ, ha_eq⟩ := ceil_decomp_sec4 ha hθ
  let n := Nat.ceil (a / θ) - 1
  have h := abs_sub_taylorY_le hθ hγ0 hγθ n (ha_eq.symm ▸ hu) z τ
  rw [ha_eq, show (n : ℝ) + (a - θ * (n : ℝ)) / θ = a / θ by field_simp [hθ.ne']; ring,
    ← hceil_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (intrinsicHolderSeminorm_nonneg _ _ _) (inv_fac_le_one n))
    (by positivity))

private lemma abs_sub_taylorZDir_unit {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ a u) (z : PhaseSpace d)
    {w : VecSpace d} (hSw : ∑ m : Fin d, |w.ofLp m| = 1) (τ : ℝ) :
    |u (expZ w τ z) - ∑ k ∈ Finset.range (Nat.ceil a),
        (τ ^ k / (k.factorial : ℝ)) * iterZDeriv w k u z| ≤
      intrinsicHolderSeminorm θ a u * |τ| ^ a := by
  obtain ⟨hceil_eq, hγ0, hγ1, ha_eq⟩ := ceil_decomp_sec4 ha zero_lt_one
  simp only [div_one, one_mul] at hceil_eq hγ0 hγ1 ha_eq
  let n := Nat.ceil a - 1
  have h := abs_sub_taylorZDir_le hθ hγ0 hγ1 n (ha_eq.symm ▸ hu) z w τ
  rw [ha_eq, hSw, Real.one_rpow, ← hceil_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (intrinsicHolderSeminorm_nonneg _ _ _) (inv_fac_le_one n))
    (by positivity))

private lemma iterY_reg_of_pos {θ a : ℝ} (hθ : 0 < θ) {u : PhaseSpace d → ℝ}
    (hu : InIntrinsicHolder θ a u) {j : ℕ} (hj : θ * (j : ℝ) < a) :
    InIntrinsicHolder θ (a - θ * (j : ℝ)) (iterYDeriv j u) ∧
      intrinsicHolderSeminorm θ (a - θ * (j : ℝ)) (iterYDeriv j u) ≤
        intrinsicHolderSeminorm θ a u :=
  (iterYExists_of_inIntrinsicHolder hθ hu hj).2

private lemma iterZDir_reg_of_pos {θ a : ℝ} (hθ : 0 < θ) {u : PhaseSpace d → ℝ}
    (hu : InIntrinsicHolder θ a u) {w : VecSpace d} (hSw : ∑ m : Fin d, |w.ofLp m| = 1)
    {k : ℕ} (hk : (k : ℝ) < a) :
    InIntrinsicHolder θ (a - (k : ℝ)) (iterZDeriv w k u) ∧
      intrinsicHolderSeminorm θ (a - (k : ℝ)) (iterZDeriv w k u) ≤
        intrinsicHolderSeminorm θ a u := by
  obtain ⟨_, hγ0, _, ha_eq⟩ := ceil_decomp_sec4 (lt_of_le_of_lt (Nat.cast_nonneg k) hk) zero_lt_one
  simp only [div_one, one_mul] at hγ0 ha_eq
  have hk_le := lt_ceil_pred_of_lt hk
  have hsub : ((Nat.ceil a - 1 - k : ℕ) : ℝ) + (a - ((Nat.ceil a - 1 : ℕ) : ℝ)) = a - (k : ℝ) := by
    rw [Nat.cast_sub hk_le]; ring
  have hr := iterZDeriv_inIntrinsicHolder hθ hγ0 (ha_eq.symm ▸ hu) w hk_le
  have hs := iterZDeriv_seminorm_le hθ hγ0 (ha_eq.symm ▸ hu) w hk_le
  rw [hsub] at hr hs; rw [ha_eq, hSw, one_pow, one_mul] at hs; exact ⟨hr, hs⟩

private lemma iterZDeriv_sign_coordBasis {θ a : ℝ} (hθ : 0 < θ) {u : PhaseSpace d → ℝ}
    (hu : InIntrinsicHolder θ a u) (i : Fin d) (s_sign : ℝ) :
    ∀ k : ℕ, (k : ℝ) < a →
      iterZDeriv (s_sign • coordBasis i) k u = (s_sign ^ k) • (ZiDeriv i)^[k] u := by
  intro k; induction k with
  | zero => intro _; ext z; simp
  | succ k ih =>
    intro hk; have hka : (k : ℝ) < a := by push_cast at hk; linarith
    obtain ⟨_, hγ0, _, ha_eq⟩ :=
      ceil_decomp_sec4 (lt_of_le_of_lt (Nat.cast_nonneg k) hka) zero_lt_one
    simp only [div_one, one_mul] at hγ0 ha_eq
    have hk_le := lt_ceil_pred_of_lt hka
    have hZ_reg : InIntrinsicHolder θ (a - (k : ℝ)) ((ZiDeriv i)^[k] u) := by
      have h := iterZiDeriv_inIntrinsicHolder hθ hγ0 (ha_eq.symm ▸ hu) i hk_le
      rwa [show ((Nat.ceil a - 1 - k : ℕ) : ℝ) + (a - ((Nat.ceil a - 1 : ℕ) : ℝ)) =
        a - (k : ℝ) by rw [Nat.cast_sub hk_le]; ring] at h
    ext z
    rw [iterZDeriv_apply, Function.iterate_succ_apply',
      show (ZDeriv (s_sign • coordBasis i))^[k] u = iterZDeriv (s_sign • coordBasis i) k u from
        funext fun p ↦ (iterZDeriv_apply _ _ _ _).symm,
      ih hka, ZDeriv_smul, ZDeriv_eq_sum_ZiDeriv hθ (by push_cast at hk; linarith) hZ_reg,
      Finset.sum_eq_single i (fun j _ hji ↦ by simp [coordBasis_apply, hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp only [PiLp.smul_apply, coordBasis_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Pi.smul_apply, Function.iterate_succ_apply', pow_succ]; ring

private lemma loop_Y_tail_bound {θ a τ : ℝ} (hθ : 0 < θ) (ha : 0 < a) (hτ : 0 < τ)
    {f : PhaseSpace d → ℝ} (hf : InIntrinsicHolder θ a f) (p : PhaseSpace d) :
    |f (expY (-(τ ^ θ)) p) - f p -
        ∑ j ∈ (Finset.range (Nat.ceil (a / θ))).filter (fun j ↦ 1 ≤ j),
          ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j f p| ≤
      intrinsicHolderSeminorm θ a f * τ ^ a := by
  have hsum : ∑ j ∈ (Finset.range (Nat.ceil (a / θ))).filter (fun j ↦ 1 ≤ j),
        ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j f p =
      (∑ j ∈ Finset.range (Nat.ceil (a / θ)),
        ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j f p) - f p := by
    rw [sum_Icc1_eq_sub_zero (Nat.ceil_pos.mpr (div_pos ha hθ))]; simp
  rw [show f (expY (-(τ ^ θ)) p) - f p -
      ∑ j ∈ (Finset.range (Nat.ceil (a / θ))).filter (fun j ↦ 1 ≤ j),
        ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j f p =
      f (expY (-(τ ^ θ)) p) - ∑ j ∈ Finset.range (Nat.ceil (a / θ)),
        ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j f p by rw [hsum]; ring]
  have htb := abs_sub_taylorY_sec4 hθ ha hf p (-(τ ^ θ))
  rwa [abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ θ), ← Real.rpow_mul hτ.le,
    mul_div_cancel₀ a hθ.ne'] at htb

private lemma loop_Z_tail_bound {θ a τ : ℝ} (hθ : 0 < θ) (ha : 0 < a) (hτ : 0 < τ)
    {w : VecSpace d} (hSw : ∑ m : Fin d, |w.ofLp m| = 1)
    {f : PhaseSpace d → ℝ} (hf : InIntrinsicHolder θ a f) (p : PhaseSpace d) :
    |f (expZ w (-τ) p) - f p -
        ∑ k ∈ (Finset.range (Nat.ceil a)).filter (fun k ↦ 1 ≤ k),
          ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k f p| ≤
      intrinsicHolderSeminorm θ a f * τ ^ a := by
  have hsum : ∑ k ∈ (Finset.range (Nat.ceil a)).filter (fun k ↦ 1 ≤ k),
        ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k f p =
      (∑ k ∈ Finset.range (Nat.ceil a),
        ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k f p) - f p := by
    rw [sum_Icc1_eq_sub_zero (Nat.ceil_pos.mpr ha)]; simp
  rw [show f (expZ w (-τ) p) - f p -
      ∑ k ∈ (Finset.range (Nat.ceil a)).filter (fun k ↦ 1 ≤ k),
        ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k f p =
      f (expZ w (-τ) p) - ∑ k ∈ Finset.range (Nat.ceil a),
        ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k f p by rw [hsum]; ring]
  have htb := abs_sub_taylorZDir_unit hθ ha hf p hSw (-τ)
  rwa [abs_neg, abs_of_pos hτ] at htb

/-! ### 2. Section 4.2: Eight-Box Commutator Loop and `[Z_i, Y] u = ∂_{x_i} u` -/

private def loopJY (θ δ : ℝ) : Finset ℕ := (Finset.range (Nat.ceil (δ / θ))).filter (fun j ↦ 1 ≤ j)
private def loopKZ (δ : ℝ) : Finset ℕ := (Finset.range (Nat.ceil δ)).filter (fun k ↦ 1 ≤ k)
private def loopSjk (θ δ : ℝ) : Finset (ℕ × ℕ) :=
  (loopJY θ δ ×ˢ loopKZ δ).filter (fun p ↦ θ * (p.1 : ℝ) + (p.2 : ℝ) < δ)

private lemma loopSjk_mem_pos {θ δ : ℝ} (hθ : 0 < θ) (hδ : 1 + θ < δ) :
    (1, 1) ∈ loopSjk θ δ ∧
    (∀ p ∈ loopSjk θ δ, 0 < δ - (θ * (p.1 : ℝ) + (p.2 : ℝ)) ∧
      δ - (θ * (p.1 : ℝ) + (p.2 : ℝ)) ≤ δ - (1 + θ) ∧ 1 ≤ p.1 ∧ 1 ≤ p.2) := by
  have h1J : 1 ∈ loopJY θ δ := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr (by rw [Nat.cast_one, one_lt_div hθ]; linarith)), le_rfl⟩
  have h1K : 1 ∈ loopKZ δ := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr (by rw [Nat.cast_one]; linarith)), le_rfl⟩
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1J, h1K⟩, by push_cast; linarith⟩,
    fun p hp ↦ ?_⟩
  obtain ⟨hprod, hlt⟩ := Finset.mem_filter.mp hp
  have hp1 : 1 ≤ p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2
  have hp2 : 1 ≤ p.2 := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).2).2
  have hp1_r : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1
  have hp2_r : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp2
  exact ⟨sub_pos.mpr hlt, by nlinarith, hp1, hp2⟩

private lemma commutator_I8_bound {θ δ : ℝ} (hθ : 0 < θ) (hδ : 1 + θ < δ)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ δ u)
    (i : Fin d) (z : PhaseSpace d) (s_sign : ℝ) (hs_abs : |s_sign| = 1) :
    ∃ C_b : ℝ, 0 ≤ C_b ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      let w : VecSpace d := s_sign • coordBasis i
      let z₃ : PhaseSpace d := expY (τ ^ θ) (expZ w τ z)
      let αp : ℕ × ℕ → ℝ := fun p ↦ δ - (θ * (p.1 : ℝ) + (p.2 : ℝ))
      let vp : ℕ × ℕ → PhaseSpace d → ℝ :=
        fun p ↦ iterZDeriv w p.2 (iterYDeriv p.1 u) - iterYDeriv p.1 (iterZDeriv w p.2 u)
      let I₈ : ℝ := ∑ p ∈ loopSjk θ δ, ((-(τ ^ θ)) ^ p.1 / (p.1.factorial : ℝ)) *
        ((-τ) ^ p.2 / (p.2.factorial : ℝ)) * intrinsicTaylorPoly θ (αp p) (vp p) z z₃
      |I₈ - (s_sign * τ ^ (1 + θ)) * (ZiDeriv i (YDeriv u) z - YDeriv (ZiDeriv i u) z)| ≤
        C_b * τ ^ (1 + θ + min 1 θ) := by
  let w : VecSpace d := s_sign • coordBasis i
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hs_abs, one_mul, EuclideanSpace.norm_eq]; simp
  let αp : ℕ × ℕ → ℝ := fun p ↦ δ - (θ * (p.1 : ℝ) + (p.2 : ℝ))
  let vp : ℕ × ℕ → PhaseSpace d → ℝ :=
    fun p ↦ iterZDeriv w p.2 (iterYDeriv p.1 u) - iterYDeriv p.1 (iterZDeriv w p.2 u)
  obtain ⟨h11_mem, hS_pos⟩ := loopSjk_mem_pos hθ hδ
  let Sk : ℝ → Finset ℕ := fun r ↦ Finset.range (Nat.floor (r / θ) + 1)
  let Sγ : ℝ → Finset (Fin d → ℕ) := fun r ↦
    Fintype.piFinset fun _ : Fin d ↦ Finset.range (Nat.floor (r / (1 + θ)) + 1)
  let Sβ : ℝ → Finset (Fin d → ℕ) := fun r ↦
    Fintype.piFinset fun _ : Fin d ↦ Finset.range (Nat.floor r + 1)
  let coeffTerm : (ℕ × ℕ) → ℕ → (Fin d → ℕ) → (Fin d → ℕ) → ℝ := fun p k' γ' β' ↦
    if homDeg θ k' γ' β' < αp p then |mixedDeriv k' γ' β' (vp p) z| /
      ((p.1.factorial : ℝ) * (p.2.factorial : ℝ) * (k'.factorial : ℝ) *
        (multiFactorial γ' : ℝ) * (multiFactorial β' : ℝ)) else 0
  let remB₁ : ℝ := ∑ p ∈ (loopSjk θ δ).erase (1, 1),
    ∑ k' ∈ Sk (αp p), ∑ γ' ∈ Sγ (αp p), ∑ β' ∈ Sβ (αp p), coeffTerm p k' γ' β'
  let remB₂ : ℝ := ∑ k' ∈ (Sk (αp (1, 1))).erase 0,
    ∑ γ' ∈ Sγ (αp (1, 1)), ∑ β' ∈ Sβ (αp (1, 1)), coeffTerm (1, 1) k' γ' β'
  let remB₃ : ℝ := ∑ γ' ∈ (Sγ (αp (1, 1))).erase 0,
    ∑ β' ∈ Sβ (αp (1, 1)), coeffTerm (1, 1) 0 γ' β'
  let remB₄ : ℝ := ∑ β' ∈ (Sβ (αp (1, 1))).erase 0, coeffTerm (1, 1) 0 0 β'
  have hcoeff_nn : ∀ p k' γ' β', 0 ≤ coeffTerm p k' γ' β' := fun p k' γ' β' ↦ by
    dsimp [coeffTerm]; split_ifs <;> positivity
  have hCb_nn : 0 ≤ remB₁ + remB₂ + remB₃ + remB₄ := by
    refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_ <;>
      repeat' (refine Finset.sum_nonneg fun _ _ ↦ ?_)
    all_goals exact hcoeff_nn ..
  refine ⟨remB₁ + remB₂ + remB₃ + remB₄, hCb_nn, fun τ hτ_pos hτ_le ↦ ?_⟩
  dsimp only
  let z₃ : PhaseSpace d := expY (τ ^ θ) (expZ w τ z)
  let I₈ : ℝ := ∑ p ∈ loopSjk θ δ, ((-(τ ^ θ)) ^ p.1 / (p.1.factorial : ℝ)) *
    ((-τ) ^ p.2 / (p.2.factorial : ℝ)) * intrinsicTaylorPoly θ (αp p) (vp p) z z₃
  have hτθ_rpow : ∀ p : ℝ, (τ ^ θ) ^ p = τ ^ (θ * p) := fun p ↦ (Real.rpow_mul hτ_pos.le θ p).symm
  have hz₃t : z₃.t - z.t = τ ^ θ := by simp [z₃, expY_t, expZ_t]
  have hz₃x : z₃.x - z.x - (z₃.t - z.t) • z.v = (τ ^ (θ + 1)) • w := by
    have hpow : τ ^ θ * τ = τ ^ (θ + 1) := by rw [Real.rpow_add hτ_pos, Real.rpow_one]
    rw [hz₃t]; simp [z₃, expY_x, expZ_x, expZ_v, smul_add, smul_smul, hpow]
  have hz₃v : z₃.v - z.v = τ • w := by simp [z₃, expY_v, expZ_v]
  let term : (ℕ × ℕ) → ℕ → (Fin d → ℕ) → (Fin d → ℕ) → ℝ := fun p k' γ' β' ↦
    ((-(τ ^ θ)) ^ p.1 / (p.1.factorial : ℝ)) * ((-τ) ^ p.2 / (p.2.factorial : ℝ)) *
      (if homDeg θ k' γ' β' < αp p then (mixedDeriv k' γ' β' (vp p) z /
        ((k'.factorial : ℝ) * (multiFactorial γ' : ℝ) * (multiFactorial β' : ℝ))) *
          (z₃.t - z.t) ^ k' * multiPow (z₃.x - z.x - (z₃.t - z.t) • z.v) γ' *
          multiPow (z₃.v - z.v) β' else 0)
  have hterm_bd : ∀ (p : ℕ × ℕ) (k' : ℕ) (γ' β' : Fin d → ℕ), 1 + θ + min 1 θ ≤
      θ * (p.1 : ℝ) + (p.2 : ℝ) + θ * (k' : ℝ) + (1 + θ) * (multiNorm γ' : ℝ) +
        (multiNorm β' : ℝ) →
      |term p k' γ' β'| ≤ coeffTerm p k' γ' β' * τ ^ (1 + θ + min 1 θ) := by
    intro p k' γ' β' hdeg_ge; dsimp only [term, coeffTerm]
    by_cases hlt : homDeg θ k' γ' β' < αp p
    · simp only [hlt, ↓reduceIte]
      have hx_norm : ‖z₃.x - z.x - (z₃.t - z.t) • z.v‖ = τ ^ (1 + θ) := by
        rw [hz₃x, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ_pos.le _), hw_norm, mul_one,
          add_comm 1 θ]
      have hv_norm : ‖z₃.v - z.v‖ = τ := by
        rw [hz₃v, norm_smul, Real.norm_of_nonneg hτ_pos.le, hw_norm, mul_one]
      have hmp_x : |multiPow (z₃.x - z.x - (z₃.t - z.t) • z.v) γ'| ≤
          τ ^ ((1 + θ) * (multiNorm γ' : ℝ)) :=
        (abs_multiPow_le _ γ').trans_eq (by rw [hx_norm, ← Real.rpow_natCast,
          ← Real.rpow_mul hτ_pos.le])
      have hmp_v : |multiPow (z₃.v - z.v) β'| ≤ τ ^ (multiNorm β' : ℝ) :=
        (abs_multiPow_le _ β').trans_eq (by rw [hv_norm, Real.rpow_natCast])
      have hτ_deg := Real.rpow_le_rpow_of_exponent_ge hτ_pos hτ_le hdeg_ge
      simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ_pos θ),
        abs_of_pos hτ_pos, Nat.abs_cast]
      calc ((τ ^ θ) ^ p.1 / (p.1.factorial : ℝ)) * (τ ^ p.2 / (p.2.factorial : ℝ)) *
            ((|mixedDeriv k' γ' β' (vp p) z| / ((k'.factorial : ℝ) * (multiFactorial γ' : ℝ) *
              (multiFactorial β' : ℝ))) * |z₃.t - z.t| ^ k' *
              |multiPow (z₃.x - z.x - (z₃.t - z.t) • z.v) γ'| * |multiPow (z₃.v - z.v) β'|)
        _ ≤ ((τ ^ θ) ^ p.1 / (p.1.factorial : ℝ)) * (τ ^ p.2 / (p.2.factorial : ℝ)) *
              ((|mixedDeriv k' γ' β' (vp p) z| / ((k'.factorial : ℝ) * (multiFactorial γ' : ℝ) *
                (multiFactorial β' : ℝ))) * (τ ^ θ) ^ k' *
                τ ^ ((1 + θ) * (multiNorm γ' : ℝ)) * τ ^ (multiNorm β' : ℝ)) := by
          gcongr; rw [hz₃t, abs_of_pos (Real.rpow_pos_of_pos hτ_pos θ)]
        _ = (|mixedDeriv k' γ' β' (vp p) z| / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ) *
              (k'.factorial : ℝ) * (multiFactorial γ' : ℝ) * (multiFactorial β' : ℝ))) *
              τ ^ (θ * (p.1 : ℝ) + (p.2 : ℝ) + θ * (k' : ℝ) +
                (1 + θ) * (multiNorm γ' : ℝ) + (multiNorm β' : ℝ)) := by
          rw [← Real.rpow_natCast (τ ^ θ) p.1, hτθ_rpow, ← Real.rpow_natCast (τ ^ θ) k',
            hτθ_rpow, ← Real.rpow_natCast τ p.2, Real.rpow_add hτ_pos, Real.rpow_add hτ_pos,
            Real.rpow_add hτ_pos, Real.rpow_add hτ_pos]; ring
        _ ≤ _ := by gcongr
    · simp only [hlt, ↓reduceIte, mul_zero, abs_zero, zero_mul, le_rfl]
  have hvp11 : vp (1, 1) z = s_sign * (ZiDeriv i (YDeriv u) z - YDeriv (ZiDeriv i u) z) := by
    have hY_reg := (step_Y_of_theta_lt hθ (by linarith : θ < δ) hu).2.1
    have hZ_fun : iterZDeriv w 1 u = s_sign • ZiDeriv i u := by
      simpa [w] using iterZDeriv_sign_coordBasis hθ hu i s_sign 1 (by push_cast; linarith)
    have hZY_fun : iterZDeriv w 1 (YDeriv u) = s_sign • ZiDeriv i (YDeriv u) := by
      simpa [w] using iterZDeriv_sign_coordBasis hθ hY_reg i s_sign 1 (by push_cast; linarith)
    simp only [vp, Pi.sub_apply, iterYDeriv_succ, iterYDeriv_zero, hZY_fun, hZ_fun, YDeriv_smul,
      Pi.smul_apply, smul_eq_mul]; ring
  have hI₈_term : I₈ = ∑ p ∈ loopSjk θ δ,
      ∑ k' ∈ Sk (αp p), ∑ γ' ∈ Sγ (αp p), ∑ β' ∈ Sβ (αp p), term p k' γ' β' := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [intrinsicTaylorPoly_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, (hS_pos p hp).1⟩ h]
    simp only [Finset.mul_sum]; rfl
  have hk0 : 0 ∈ Sk (αp (1, 1)) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hγ0 : (0 : Fin d → ℕ) ∈ Sγ (αp (1, 1)) :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (Nat.succ_pos _)
  have hβ0 : (0 : Fin d → ℕ) ∈ Sβ (αp (1, 1)) :=
    Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (Nat.succ_pos _)
  have hlead : term (1, 1) 0 0 0 =
      (s_sign * τ ^ (1 + θ)) * (ZiDeriv i (YDeriv u) z - YDeriv (ZiDeriv i u) z) := by
    have hpow0 : τ ^ θ * τ = τ ^ (1 + θ) := by
      rw [add_comm 1 θ, Real.rpow_add hτ_pos, Real.rpow_one]
    have hmp0 : ∀ x : VecSpace d, multiPow x 0 = 1 := fun x ↦ by simp [multiPow_apply]
    dsimp only [term]
    rw [show homDeg θ 0 (0 : Fin d → ℕ) 0 = 0 by simp [homDeg_apply, multiNorm_apply],
      ite_eq_left_iff.mpr fun h ↦ absurd (hS_pos (1, 1) h11_mem).1 h, mixedDeriv_apply,
      iterYDeriv_zero, partialV_zero_idx, partialX_zero_idx, hvp11,
      show (multiFactorial (0 : Fin d → ℕ) : ℝ) = 1 by simp [multiFactorial_apply]]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, pow_zero, Nat.factorial_zero,
      hmp0, mul_one]
    rw [show (-(τ ^ θ)) * (-τ) * (s_sign * (ZiDeriv i (YDeriv u) z - YDeriv (ZiDeriv i u) z)) =
      (s_sign * (τ ^ θ * τ)) * (ZiDeriv i (YDeriv u) z - YDeriv (ZiDeriv i u) z) by ring, hpow0]
  change |I₈ - _| ≤ _
  rw [hI₈_term, ← Finset.add_sum_erase _ _ h11_mem, ← Finset.add_sum_erase _ _ hk0,
    ← Finset.add_sum_erase _ _ hγ0, ← Finset.add_sum_erase _ _ hβ0, hlead,
    add_assoc, add_assoc, add_assoc, add_sub_cancel_left]
  have hmin_θ : min 1 θ ≤ θ := min_le_right 1 θ
  have hmin_1 : min 1 θ ≤ 1 := min_le_left 1 θ
  have hb_sum : ∀ (p : ℕ × ℕ) (S_k : Finset ℕ) (S_γ S_β : Finset (Fin d → ℕ)),
      (∀ k' ∈ S_k, ∀ γ' ∈ S_γ, ∀ β' ∈ S_β, 1 + θ + min 1 θ ≤ θ * (p.1 : ℝ) + (p.2 : ℝ) +
        θ * (k' : ℝ) + (1 + θ) * (multiNorm γ' : ℝ) + (multiNorm β' : ℝ)) →
      |∑ k' ∈ S_k, ∑ γ' ∈ S_γ, ∑ β' ∈ S_β, term p k' γ' β'| ≤
        (∑ k' ∈ S_k, ∑ γ' ∈ S_γ, ∑ β' ∈ S_β, coeffTerm p k' γ' β') *
          τ ^ (1 + θ + min 1 θ) := fun p S_k S_γ S_β hge ↦ by
    simp_rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k' hk' ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun γ' hγ' ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β' hβ' ↦
          hterm_bd p k' γ' β' (hge k' hk' γ' hγ' β' hβ'))))
  have hb₁ : |∑ p ∈ (loopSjk θ δ).erase (1, 1), ∑ k' ∈ Sk (αp p), ∑ γ' ∈ Sγ (αp p),
      ∑ β' ∈ Sβ (αp p), term p k' γ' β'| ≤ remB₁ * τ ^ (1 + θ + min 1 θ) := by
    dsimp only [remB₁]; rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    obtain ⟨_, _, hp1, hp2⟩ := hS_pos p (Finset.mem_erase.mp hp).2
    have hge_p : 1 + θ + min 1 θ ≤ θ * (p.1 : ℝ) + (p.2 : ℝ) := by
      rcases eq_or_lt_of_le hp1 with hp1_eq | hp1_gt
      · have hp2_ne : p.2 ≠ 1 := fun h ↦
          (Finset.mem_erase.mp hp).1 (Prod.ext hp1_eq.symm h)
        have hp2_gt : (2 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ p.2)
        rw [← hp1_eq]; push_cast; linarith [hmin_1]
      · have : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1_gt
        have : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hp2
        nlinarith [hmin_θ]
    exact hb_sum p _ _ _ fun k' _ γ' _ β' _ ↦ by
      have : 0 ≤ θ * (k' : ℝ) + (1 + θ) * (multiNorm γ' : ℝ) + (multiNorm β' : ℝ) := by positivity
      linarith
  have hb₂ : |∑ k' ∈ (Sk (αp (1, 1))).erase 0, ∑ γ' ∈ Sγ (αp (1, 1)), ∑ β' ∈ Sβ (αp (1, 1)),
      term (1, 1) k' γ' β'| ≤ remB₂ * τ ^ (1 + θ + min 1 θ) := by
    dsimp only [remB₂]
    exact hb_sum (1, 1) _ _ _ fun k' hk' γ' _ β' _ ↦ by
      have hk'_r : (1 : ℝ) ≤ (k' : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.mem_erase.mp hk').1
      have : 0 ≤ (1 + θ) * (multiNorm γ' : ℝ) + (multiNorm β' : ℝ) := by positivity
      push_cast; nlinarith
  have hb₃ : |∑ γ' ∈ (Sγ (αp (1, 1))).erase 0, ∑ β' ∈ Sβ (αp (1, 1)),
      term (1, 1) 0 γ' β'| ≤ remB₃ * τ ^ (1 + θ + min 1 θ) := by
    dsimp only [remB₃]
    simpa only [Finset.sum_singleton] using hb_sum (1, 1) {0} _ _ fun k' hk' γ' hγ' β' _ ↦ by
      rw [Finset.mem_singleton.mp hk']
      have hγ'_r := one_le_multiNorm_of_ne (Finset.mem_erase.mp hγ').1
      have : 0 ≤ (multiNorm β' : ℝ) := Nat.cast_nonneg _
      push_cast; nlinarith
  have hb₄ : |∑ β' ∈ (Sβ (αp (1, 1))).erase 0, term (1, 1) 0 0 β'| ≤
      remB₄ * τ ^ (1 + θ + min 1 θ) := by
    dsimp only [remB₄]
    simpa only [Finset.sum_singleton] using hb_sum (1, 1) {0} {0} _ fun k' hk' γ' hγ' β' hβ' ↦ by
      rw [Finset.mem_singleton.mp hk', Finset.mem_singleton.mp hγ']
      have hmn0 : multiNorm (0 : Fin d → ℕ) = 0 := by simp [multiNorm_apply]
      have hβ'_r := one_le_multiNorm_of_ne (Finset.mem_erase.mp hβ').1
      rw [hmn0]; push_cast; linarith
  refine ((abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans
    (add_le_add le_rfl (abs_add_le _ _))))).trans ?_
  have hring : ((remB₁ + remB₂ + remB₃ + remB₄) * τ ^ (1 + θ + min 1 θ)) =
      remB₁ * τ ^ (1 + θ + min 1 θ) + remB₂ * τ ^ (1 + θ + min 1 θ) +
      remB₃ * τ ^ (1 + θ + min 1 θ) + remB₄ * τ ^ (1 + θ + min 1 θ) := by ring
  linarith [hb₁, hb₂, hb₃, hb₄, hring]

private lemma commutator_loop_bound {θ δ : ℝ} (hθ : 0 < θ) (hδ : 1 + θ < δ)
    (hIH : ∀ {a : ℝ}, 0 < a → a ≤ δ - (1 + θ) → ∀ {f : PhaseSpace d → ℝ},
      InIntrinsicHolder θ a f → Part1At θ a f)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ δ u)
    (i : Fin d) (z : PhaseSpace d) (s_sign : ℝ) (hs : s_sign = 1 ∨ s_sign = -1) :
    ∃ C_a C_b : ℝ, 0 ≤ C_a ∧ 0 ≤ C_b ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      |(u ⟨z.t, z.x + (s_sign * τ ^ (1 + θ)) • coordBasis i, z.v⟩ - u z) /
          (s_sign * τ ^ (1 + θ)) -
        (ZiDeriv i (YDeriv u) z - YDeriv (ZiDeriv i u) z)| ≤
        C_a * τ ^ (δ - (1 + θ)) + C_b * τ ^ (min 1 θ) := by
  have hs_abs : |s_sign| = 1 := by rcases hs with rfl | rfl <;> simp
  have hs_ne : s_sign ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let w : VecSpace d := s_sign • coordBasis i
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hs_abs, one_mul, EuclideanSpace.norm_eq]; simp
  have hSw : ∑ m : Fin d, |w.ofLp m| = 1 := by
    rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [w, coordBasis_apply, hm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp [w, coordBasis_apply, hs_abs]
  let M := intrinsicHolderSeminorm θ δ u
  have hM : 0 ≤ M := intrinsicHolderSeminorm_nonneg θ δ u
  let J_Y := loopJY θ δ; let K_Z := loopKZ δ; let S_jk := loopSjk θ δ
  have hJ_lt : ∀ j ∈ J_Y, 1 ≤ j ∧ θ * (j : ℝ) < δ := fun j hj ↦
    ⟨(Finset.mem_filter.mp hj).2,
      (lt_div_iff₀' hθ).mp (Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1))⟩
  have hK_lt : ∀ k ∈ K_Z, 1 ≤ k ∧ (k : ℝ) < δ := fun k hk ↦
    ⟨(Finset.mem_filter.mp hk).2,
      Nat.lt_ceil.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)⟩
  let αp : ℕ × ℕ → ℝ := fun p ↦ δ - (θ * (p.1 : ℝ) + (p.2 : ℝ))
  let vp : ℕ × ℕ → PhaseSpace d → ℝ :=
    fun p ↦ iterZDeriv w p.2 (iterYDeriv p.1 u) - iterYDeriv p.1 (iterZDeriv w p.2 u)
  have hS_pos := (loopSjk_mem_pos hθ hδ).2
  have hvp_reg : ∀ p ∈ S_jk, InIntrinsicHolder θ (αp p) (vp p) ∧
      intrinsicHolderSeminorm θ (αp p) (vp p) ≤ 2 * M := fun p hp ↦ by
    obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hY_reg, _⟩ := iterY_reg_of_pos hθ hu (hJ_lt p.1 (Finset.mem_product.mp hprod).1).2
    obtain ⟨hZY_reg, hZY_sem⟩ := iterZDir_reg_of_pos hθ hY_reg hSw
      (by linarith [(hS_pos p hp).1] : (p.2 : ℝ) < δ - θ * (p.1 : ℝ))
    obtain ⟨hZ_reg, _⟩ := iterZDir_reg_of_pos hθ hu hSw
      (hK_lt p.2 (Finset.mem_product.mp hprod).2).2
    obtain ⟨hYZ_reg, hYZ_sem⟩ := iterY_reg_of_pos hθ hZ_reg
      (by linarith [(hS_pos p hp).1] : θ * (p.1 : ℝ) < δ - (p.2 : ℝ))
    rw [show δ - θ * (p.1 : ℝ) - (p.2 : ℝ) = αp p by dsimp [αp]; ring] at hZY_reg hZY_sem
    rw [show δ - (p.2 : ℝ) - θ * (p.1 : ℝ) = αp p by dsimp [αp]; ring] at hYZ_reg hYZ_sem
    refine ⟨inIntrinsicHolder_sub hZY_reg hYZ_reg, ?_⟩
    have hadd := intrinsicHolderSeminorm_add_le hZY_reg (inIntrinsicHolder_smul (-1) hYZ_reg)
    rw [intrinsicHolderSeminorm_smul (-1) hYZ_reg, abs_neg, abs_one, one_mul,
      show iterZDeriv w p.2 (iterYDeriv p.1 u) + (-1 : ℝ) • iterYDeriv p.1 (iterZDeriv w p.2 u) =
        vp p from funext fun q ↦ by simp [vp, sub_eq_add_neg]] at hadd
    exact hadd.trans (by linarith)
  let Cp_fun : ℕ × ℕ → ℝ := fun p ↦ if hp : p ∈ S_jk then
    Classical.choose (intrinsicTaylor_of_part1 (d := d) hθ (hS_pos p hp).1) else 0
  have hCp_spec : ∀ p, (hp : p ∈ S_jk) → 0 < Cp_fun p ∧
      ∀ z₀ z' : PhaseSpace d, |vp p z' - intrinsicTaylorPoly θ (αp p) (vp p) z₀ z'| ≤
        Cp_fun p * intrinsicHolderSeminorm θ (αp p) (vp p) * quasiDist θ z' z₀ ^ (αp p) := by
    intro p hp; dsimp only [Cp_fun]; split_ifs
    have hspec := Classical.choose_spec (intrinsicTaylor_of_part1 (d := d) hθ (hS_pos p hp).1)
    exact ⟨hspec.1,
      hspec.2 (hvp_reg p hp).1 (hIH (hS_pos p hp).1 (hS_pos p hp).2.1 (hvp_reg p hp).1)⟩
  let sumJ : ℝ := ∑ j ∈ J_Y, (1 / (j.factorial : ℝ))
  let sumK : ℝ := ∑ k ∈ K_Z, (1 / (k.factorial : ℝ))
  let C₇ : ℝ := ∑ p ∈ S_jk, (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
    (Cp_fun p * 2 * (3 : ℝ) ^ (αp p))
  obtain ⟨C_b, hCb_nn, hI8_all⟩ := commutator_I8_bound hθ hδ hu i z s_sign hs_abs
  have hC₇_nn : 0 ≤ C₇ := Finset.sum_nonneg fun p hp ↦
    mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (hCp_spec p hp).1.le zero_le_two) (by positivity))
  let C_a : ℝ := (4 + sumJ + sumK + C₇) * M
  have hCa_nn : 0 ≤ C_a := mul_nonneg (add_nonneg (add_nonneg (add_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ by positivity))
    (Finset.sum_nonneg fun _ _ ↦ by positivity)) hC₇_nn) hM
  refine ⟨C_a, C_b, hCa_nn, hCb_nn, fun τ hτ_pos hτ_le ↦ ?_⟩
  let z₂ : PhaseSpace d := expZ w τ z
  let z₃ : PhaseSpace d := expY (τ ^ θ) z₂
  let z₄ : PhaseSpace d := expZ w (-τ) z₃
  let z₅ : PhaseSpace d := expY (-(τ ^ θ)) z₄
  have hz₄_eq : z₄ = expZ (-w) τ z₃ := by ext <;> simp [z₄, expZ_def, neg_smul, smul_neg]
  have hz₅_eq : z₅ = ⟨z.t, z.x + (s_sign * τ ^ (1 + θ)) • coordBasis i, z.v⟩ := by
    have hloop := exp_commutator_loop hθ hτ_pos.le w z
    rw [← hz₄_eq] at hloop; change z₅ = _ at hloop
    rw [hloop]; ext <;> simp [w, smul_smul, add_comm 1 θ, mul_comm s_sign]
  have hz₂_eq : z₂ = expY (-(τ ^ θ)) z₃ := by simp [z₃, ← expY_add]
  have hz_eq : z = expZ w (-τ) z₂ := by simp [z₂, ← expZ_add]
  have hz₃t : z₃.t - z.t = τ ^ θ := by simp [z₃, z₂, expY_t, expZ_t]
  have hz₃x : z₃.x - z.x - (z₃.t - z.t) • z.v = (τ ^ (θ + 1)) • w := by
    have hpow : τ ^ θ * τ = τ ^ (θ + 1) := by rw [Real.rpow_add hτ_pos, Real.rpow_one]
    rw [hz₃t]; simp [z₃, z₂, expY_x, expZ_x, expZ_v, smul_add, smul_smul, hpow]
  have hz₃v : z₃.v - z.v = τ • w := by simp [z₃, z₂, expY_v, expZ_v]
  let I₁ := u z₅ - u z₄ - ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j u z₄
  let I₂ := u z₄ - u z₃ - ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k u z₃
  let I₃ := u z₃ - u z₂ + ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j u z₃
  let I₄ := u z₂ - u z + ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k u z₂
  let I₅₁ := ∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) *
    (iterYDeriv j u z₄ - iterYDeriv j u z₃ -
      ∑ k ∈ (Finset.range (Nat.ceil (δ - θ * (j : ℝ)))).filter (fun k ↦ 1 ≤ k),
        ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k (iterYDeriv j u) z₃)
  let I₆₁ := ∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) *
    (iterZDeriv w k u z₃ - iterZDeriv w k u z₂ +
      ∑ j ∈ (Finset.range (Nat.ceil ((δ - (k : ℝ)) / θ))).filter (fun j ↦ 1 ≤ j),
        ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j (iterZDeriv w k u) z₃)
  let I₇ := ∑ p ∈ S_jk, ((-(τ ^ θ)) ^ p.1 / (p.1.factorial : ℝ)) *
    ((-τ) ^ p.2 / (p.2.factorial : ℝ)) * (vp p z₃ - intrinsicTaylorPoly θ (αp p) (vp p) z z₃)
  let I₈ := ∑ p ∈ S_jk, ((-(τ ^ θ)) ^ p.1 / (p.1.factorial : ℝ)) *
    ((-τ) ^ p.2 / (p.2.factorial : ℝ)) * intrinsicTaylorPoly θ (αp p) (vp p) z z₃
  let g1 : ℕ → ℕ → ℝ := fun j k ↦
    ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * ((-τ) ^ k / (k.factorial : ℝ)) *
      iterZDeriv w k (iterYDeriv j u) z₃
  let g2 : ℕ → ℕ → ℝ := fun j k ↦
    ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * ((-τ) ^ k / (k.factorial : ℝ)) *
      iterYDeriv j (iterZDeriv w k u) z₃
  have hS_split₁ : (∑ j ∈ J_Y, ∑ k ∈ (Finset.range (Nat.ceil (δ - θ * (j : ℝ)))).filter
      (fun k ↦ 1 ≤ k), g1 j k) = ∑ p ∈ S_jk, g1 p.1 p.2 := by
    rw [show ∑ p ∈ S_jk, g1 p.1 p.2 = ∑ j ∈ J_Y, ∑ k ∈ K_Z,
      if θ * (j : ℝ) + (k : ℝ) < δ then g1 j k else 0 from by
        dsimp only [S_jk, loopSjk]; rw [Finset.sum_filter, Finset.sum_product]]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt := (hJ_lt j hj).2; have hθj : 0 ≤ θ * (j : ℝ) := mul_nonneg hθ.le (Nat.cast_nonneg j)
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, K_Z, loopKZ]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨Nat.lt_ceil.mpr (by linarith [Nat.lt_ceil.mp h1]), h2⟩,
      by linarith [Nat.lt_ceil.mp h1]⟩, fun ⟨⟨_, h2⟩, h⟩ ↦ ⟨Nat.lt_ceil.mpr (by linarith), h2⟩⟩
  have hS_split₂ : (∑ k ∈ K_Z, ∑ j ∈ (Finset.range (Nat.ceil ((δ - (k : ℝ)) / θ))).filter
      (fun j ↦ 1 ≤ j), ((-τ) ^ k / (k.factorial : ℝ)) * ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) *
        iterYDeriv j (iterZDeriv w k u) z₃) = ∑ p ∈ S_jk, g2 p.1 p.2 := by
    rw [show ∑ p ∈ S_jk, g2 p.1 p.2 = ∑ k ∈ K_Z, ∑ j ∈ J_Y,
      if θ * (j : ℝ) + (k : ℝ) < δ then g2 j k else 0 from by
        dsimp only [S_jk, loopSjk]; rw [Finset.sum_filter, Finset.sum_product_right]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt := (hK_lt k hk).2; have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul : ∀ j, ((-τ) ^ k / (k.factorial : ℝ)) * ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) *
        iterYDeriv j (iterZDeriv w k u) z₃ = g2 j k := fun j ↦ by dsimp [g2]; ring
    simp_rw [hmul]; rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_filter, Finset.mem_range, J_Y, loopJY]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨Nat.lt_ceil.mpr ((lt_div_iff₀' hθ).mpr (by
        linarith [(lt_div_iff₀' hθ).mp (Nat.lt_ceil.mp h1)])), h2⟩,
      by linarith [(lt_div_iff₀' hθ).mp (Nat.lt_ceil.mp h1)]⟩,
      fun ⟨⟨_, h2⟩, h⟩ ↦ ⟨Nat.lt_ceil.mpr ((lt_div_iff₀' hθ).mpr (by linarith)), h2⟩⟩
  have hdecomp : u z₅ - u z = I₁ + I₂ + I₃ + I₄ + I₅₁ + I₆₁ + I₇ + I₈ := by
    have h5 : (∑ j ∈ J_Y, ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) *
          (iterYDeriv j u z₄ - iterYDeriv j u z₃)) - I₅₁ = ∑ p ∈ S_jk, g1 p.1 p.2 := by
      rw [← hS_split₁]; dsimp only [I₅₁, g1]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [mul_sub, Finset.mul_sum, ← mul_assoc]; ring
    have h6 : (∑ k ∈ K_Z, ((-τ) ^ k / (k.factorial : ℝ)) *
          (iterZDeriv w k u z₃ - iterZDeriv w k u z₂)) - I₆₁ = -∑ p ∈ S_jk, g2 p.1 p.2 := by
      rw [← hS_split₂]; dsimp only [I₆₁]; rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [mul_sub, mul_add, Finset.mul_sum, ← mul_assoc]; ring
    have h78 : I₇ + I₈ = ∑ p ∈ S_jk, g1 p.1 p.2 - ∑ p ∈ S_jk, g2 p.1 p.2 := by
      dsimp only [I₇, I₈, g1, g2]; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [vp, Pi.sub_apply]; ring
    simp only [mul_sub, Finset.sum_sub_distrib] at h5 h6
    dsimp only [I₁, I₂, I₃, I₄] at *; linarith
  have hτθ_rpow : ∀ p : ℝ, (τ ^ θ) ^ p = τ ^ (θ * p) := fun p ↦ (Real.rpow_mul hτ_pos.le θ p).symm
  have hI₁ : |I₁| ≤ M * τ ^ δ := loop_Y_tail_bound hθ (by linarith) hτ_pos hu z₄
  have hI₂ : |I₂| ≤ M * τ ^ δ := loop_Z_tail_bound hθ (by linarith) hτ_pos hSw hu z₃
  have hI₃ : |I₃| ≤ M * τ ^ δ := by
    rw [show I₃ = -(u (expY (-(τ ^ θ)) z₃) - u z₃ - ∑ j ∈ J_Y,
      ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j u z₃) by
      dsimp only [I₃]; rw [← hz₂_eq]; ring, abs_neg]
    exact loop_Y_tail_bound hθ (by linarith) hτ_pos hu z₃
  have hI₄ : |I₄| ≤ M * τ ^ δ := by
    rw [show I₄ = -(u (expZ w (-τ) z₂) - u z₂ - ∑ k ∈ K_Z,
      ((-τ) ^ k / (k.factorial : ℝ)) * iterZDeriv w k u z₂) by
      dsimp only [I₄]; rw [← hz_eq]; ring, abs_neg]
    exact loop_Z_tail_bound hθ (by linarith) hτ_pos hSw hu z₂
  have hI₅₁ : |I₅₁| ≤ sumJ * M * τ ^ δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (le_trans (Finset.sum_le_sum (g := fun j ↦ (1 / (j.factorial : ℝ)) * (M * τ ^ δ))
        fun j hj ↦ ?_) (le_of_eq (by dsimp only [sumJ]; rw [← Finset.sum_mul]; ring)))
    obtain ⟨hYj_reg, hYj_sem⟩ := iterY_reg_of_pos hθ hu (hJ_lt j hj).2
    have hpow_tot : (τ ^ θ) ^ j * τ ^ (δ - θ * (j : ℝ)) = τ ^ δ := by
      rw [← Real.rpow_natCast (τ ^ θ) j, hτθ_rpow, ← Real.rpow_add hτ_pos]; congr 1; ring
    have hbd := loop_Z_tail_bound hθ (sub_pos.mpr (hJ_lt j hj).2) hτ_pos hSw hYj_reg z₃
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos (Real.rpow_pos_of_pos hτ_pos θ),
      Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_right hYj_sem
      (by positivity))) (by positivity)).trans_eq (by rw [← hpow_tot]; ring)
  have hI₆₁ : |I₆₁| ≤ sumK * M * τ ^ δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (le_trans (Finset.sum_le_sum (g := fun k ↦ (1 / (k.factorial : ℝ)) * (M * τ ^ δ))
        fun k hk ↦ ?_) (le_of_eq (by dsimp only [sumK]; rw [← Finset.sum_mul]; ring)))
    obtain ⟨hZk_reg, hZk_sem⟩ := iterZDir_reg_of_pos hθ hu hSw (hK_lt k hk).2
    have hpow_tot : τ ^ k * τ ^ (δ - (k : ℝ)) = τ ^ δ := by
      rw [← Real.rpow_natCast τ k, ← Real.rpow_add hτ_pos]; congr 1; ring
    have hbd := loop_Y_tail_bound hθ (sub_pos.mpr (hK_lt k hk).2) hτ_pos hZk_reg z₃
    rw [show iterZDeriv w k u z₃ - iterZDeriv w k u z₂ +
        ∑ j ∈ (Finset.range (Nat.ceil ((δ - (k : ℝ)) / θ))).filter (fun j ↦ 1 ≤ j),
          ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j (iterZDeriv w k u) z₃ =
        -(iterZDeriv w k u (expY (-(τ ^ θ)) z₃) - iterZDeriv w k u z₃ -
          ∑ j ∈ (Finset.range (Nat.ceil ((δ - (k : ℝ)) / θ))).filter (fun j ↦ 1 ≤ j),
            ((-(τ ^ θ)) ^ j / (j.factorial : ℝ)) * iterYDeriv j (iterZDeriv w k u) z₃) by
      rw [← hz₂_eq]; ring]
    rw [abs_mul, abs_neg, abs_div, abs_pow, abs_neg, abs_of_pos hτ_pos, Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_right hZk_sem
      (by positivity))) (by positivity)).trans_eq (by rw [← hpow_tot]; ring)
  have hqd_z₃ : quasiDist θ z₃ z = 3 * τ := by
    rw [quasiDist_eq_add, hz₃x, hz₃t, hz₃v, abs_of_pos (Real.rpow_pos_of_pos hτ_pos θ),
      norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hτ_pos.le _), hw_norm, mul_one,
      norm_smul, Real.norm_of_nonneg hτ_pos.le, hw_norm, mul_one,
      ← Real.rpow_mul hτ_pos.le, mul_one_div_cancel hθ.ne', Real.rpow_one,
      ← Real.rpow_mul hτ_pos.le, mul_one_div_cancel (by linarith : θ + 1 ≠ 0), Real.rpow_one]; ring
  have hI₇ : |I₇| ≤ C₇ * M * τ ^ δ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum
      (g := fun p ↦ (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
        (Cp_fun p * 2 * (3 : ℝ) ^ (αp p)) * (M * τ ^ δ)) fun p hp ↦ ?_)
      (le_of_eq (by dsimp only [C₇]; rw [← Finset.sum_mul]; ring)))
    have hrem := (hCp_spec p hp).2 z z₃
    rw [hqd_z₃, Real.mul_rpow (by positivity) hτ_pos.le] at hrem
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_pow, abs_pow, abs_neg, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hτ_pos θ), abs_of_pos hτ_pos, Nat.abs_cast, Nat.abs_cast]
    have hpow_tot : (τ ^ θ) ^ p.1 * τ ^ p.2 * τ ^ αp p = τ ^ δ := by
      rw [← Real.rpow_natCast (τ ^ θ) p.1, hτθ_rpow, ← Real.rpow_natCast τ p.2,
        ← Real.rpow_add hτ_pos, ← Real.rpow_add hτ_pos]; congr 1; dsimp [αp]; ring
    exact (mul_le_mul_of_nonneg_left (hrem.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hvp_reg p hp).2 (hCp_spec p hp).1.le) (by positivity)))
      (by positivity)).trans_eq (by rw [← hpow_tot]; ring)
  have hI₈ := hI8_all τ hτ_pos hτ_le
  have h17 : |I₁ + I₂ + I₃ + I₄ + I₅₁ + I₆₁ + I₇| ≤ C_a * τ ^ δ := by
    have htri : |I₁ + I₂ + I₃ + I₄ + I₅₁ + I₆₁ + I₇| ≤
        |I₁| + |I₂| + |I₃| + |I₄| + |I₅₁| + |I₆₁| + |I₇| := by
      linarith [abs_add_le (I₁ + I₂ + I₃ + I₄ + I₅₁ + I₆₁) I₇,
        abs_add_le (I₁ + I₂ + I₃ + I₄ + I₅₁) I₆₁, abs_add_le (I₁ + I₂ + I₃ + I₄) I₅₁,
        abs_add_le (I₁ + I₂ + I₃) I₄, abs_add_le (I₁ + I₂) I₃, abs_add_le I₁ I₂]
    refine htri.trans ?_; dsimp only [C_a]; linarith [hI₁, hI₂, hI₃, hI₄, hI₅₁, hI₆₁, hI₇]
  have hnum : |u ⟨z.t, z.x + (s_sign * τ ^ (1 + θ)) • coordBasis i, z.v⟩ - u z -
        (s_sign * τ ^ (1 + θ)) * (ZiDeriv i (YDeriv u) z - YDeriv (ZiDeriv i u) z)| ≤
      C_a * τ ^ δ + C_b * τ ^ (1 + θ + min 1 θ) := by
    rw [← hz₅_eq, hdecomp, show I₁ + I₂ + I₃ + I₄ + I₅₁ + I₆₁ + I₇ + I₈ -
        (s_sign * τ ^ (1 + θ)) * (ZiDeriv i (YDeriv u) z - YDeriv (ZiDeriv i u) z) =
      (I₁ + I₂ + I₃ + I₄ + I₅₁ + I₆₁ + I₇) +
        (I₈ - (s_sign * τ ^ (1 + θ)) * (ZiDeriv i (YDeriv u) z - YDeriv (ZiDeriv i u) z)) by ring]
    exact (abs_add_le _ _).trans (add_le_add h17 hI₈)
  have hdenom_pos : 0 < τ ^ (1 + θ) := Real.rpow_pos_of_pos hτ_pos _
  rw [show (u ⟨z.t, z.x + (s_sign * τ ^ (1 + θ)) • coordBasis i, z.v⟩ - u z) /
      (s_sign * τ ^ (1 + θ)) - (ZiDeriv i (YDeriv u) z - YDeriv (ZiDeriv i u) z) =
      (u ⟨z.t, z.x + (s_sign * τ ^ (1 + θ)) • coordBasis i, z.v⟩ - u z -
        (s_sign * τ ^ (1 + θ)) * (ZiDeriv i (YDeriv u) z - YDeriv (ZiDeriv i u) z)) /
        (s_sign * τ ^ (1 + θ)) by field_simp [hs_ne, hdenom_pos.ne'],
    abs_div, abs_mul, hs_abs, one_mul, abs_of_pos hdenom_pos, div_le_iff₀ hdenom_pos]
  rw [show τ ^ δ = τ ^ (δ - (1 + θ)) * τ ^ (1 + θ) by rw [← Real.rpow_add hτ_pos]; congr 1; ring,
    show τ ^ (1 + θ + min 1 θ) = τ ^ (min 1 θ) * τ ^ (1 + θ) by
      rw [← Real.rpow_add hτ_pos]; ring_nf] at hnum
  exact hnum.trans_eq (by ring)

private lemma step_Xi_of_IH {θ δ : ℝ} (hθ : 0 < θ) (hδ : 1 + θ < δ)
    (hIH : ∀ {a : ℝ}, 0 < a → a ≤ δ - (1 + θ) → ∀ {f : PhaseSpace d → ℝ},
      InIntrinsicHolder θ a f → Part1At θ a f)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ δ u) :
    (∀ (i : Fin d) z, XiDifferentiableAt i u z ∧
      XiDeriv i u z = ZiDeriv i (YDeriv u) z - YDeriv (ZiDeriv i u) z) ∧
    (∀ i : Fin d, InIntrinsicHolder θ (δ - (1 + θ)) (XiDeriv i u)) ∧
    ∑ i : Fin d, intrinsicHolderSeminorm θ (δ - (1 + θ)) (XiDeriv i u) ≤
      intrinsicHolderSeminorm θ δ u := by
  have hdiff_eq : ∀ (i : Fin d) z,
      HasDerivAt (fun r : ℝ ↦ u ⟨z.t, z.x + r • coordBasis i, z.v⟩)
        (ZiDeriv i (YDeriv u) z - YDeriv (ZiDeriv i u) z) 0 := fun i z ↦ by
    obtain ⟨Ca1, Cb1, hCa1, hCb1, hb1⟩ := commutator_loop_bound hθ hδ hIH hu i z 1 (Or.inl rfl)
    obtain ⟨Ca2, Cb2, hCa2, hCb2, hb2⟩ := commutator_loop_bound hθ hδ hIH hu i z (-1) (Or.inr rfl)
    let Ca := max Ca1 Ca2; let Cb := max Cb1 Cb2
    have hCa : 0 ≤ Ca := le_trans hCa1 (le_max_left _ _)
    have hCb : 0 ≤ Cb := le_trans hCb1 (le_max_left _ _)
    have hbd_all : ∀ r : ℝ, r ≠ 0 → |r| ≤ 1 →
        |(u ⟨z.t, z.x + r • coordBasis i, z.v⟩ - u z) / r -
          (ZiDeriv i (YDeriv u) z - YDeriv (ZiDeriv i u) z)| ≤
          Ca * (|r| ^ (1 / (1 + θ))) ^ (δ - (1 + θ)) +
          Cb * (|r| ^ (1 / (1 + θ))) ^ (min 1 θ) := fun r hr hrl ↦ by
      let τ := |r| ^ (1 / (1 + θ))
      have hτ_pos : 0 < τ := Real.rpow_pos_of_pos (abs_pos.mpr hr) _
      have hτ_le : τ ≤ 1 := Real.rpow_le_one (abs_nonneg r) hrl (by positivity)
      have hτ_pow : τ ^ (1 + θ) = |r| := by
        dsimp [τ]; rw [← Real.rpow_mul (abs_nonneg r), one_div_mul_cancel (by linarith),
          Real.rpow_one]
      rcases lt_or_gt_of_ne hr with hr_neg | hr_pos
      · have h := hb2 τ hτ_pos hτ_le
        rw [show (-1 : ℝ) * τ ^ (1 + θ) = r by rw [hτ_pow, abs_of_neg hr_neg]; ring] at h
        exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      · have h := hb1 τ hτ_pos hτ_le
        rw [show (1 : ℝ) * τ ^ (1 + θ) = r by rw [hτ_pow, abs_of_pos hr_pos, one_mul]] at h
        exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have htend : Tendsto (fun r : ℝ ↦ Ca * (|r| ^ (1 / (1 + θ))) ^ (δ - (1 + θ)) +
        Cb * (|r| ^ (1 / (1 + θ))) ^ (min 1 θ)) (𝓝 0) (𝓝 0) := by
      have h0_τ : Tendsto (fun r : ℝ ↦ |r| ^ (1 / (1 + θ))) (𝓝 0) (𝓝 0) := by
        have ht := ((Real.continuous_rpow_const (by positivity : 0 ≤ 1 / (1 + θ))).comp
          continuous_abs).tendsto 0
        have h00 : ((fun x : ℝ ↦ x ^ (1 / (1 + θ))) ∘ abs) 0 = 0 := by
          dsimp; simp only [abs_zero, one_div]; exact Real.zero_rpow (inv_ne_zero (by positivity))
        rwa [h00] at ht
      have h0_a : Tendsto (fun r : ℝ ↦ (|r| ^ (1 / (1 + θ))) ^ (δ - (1 + θ))) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow (sub_pos.mpr hδ).ne'] using
          h0_τ.rpow_const (p := δ - (1 + θ)) (Or.inr (sub_pos.mpr hδ).le)
      have h0_b : Tendsto (fun r : ℝ ↦ (|r| ^ (1 / (1 + θ))) ^ (min 1 θ)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow (lt_min zero_lt_one hθ).ne'] using
          h0_τ.rpow_const (p := min 1 θ) (Or.inr (lt_min zero_lt_one hθ).le)
      simpa using (tendsto_const_nhds.mul h0_a).add (tendsto_const_nhds.mul h0_b)
    obtain ⟨η, hη, hη_ball⟩ := Metric.tendsto_nhds_nhds.mp htend (ε / 2) (by positivity)
    refine ⟨min 1 η, lt_min zero_lt_one hη, fun r hr_mem hr_lt ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hr_lt
    have hball := hη_ball (by
      rw [Real.dist_eq, sub_zero]; exact lt_of_lt_of_le hr_lt (min_le_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hball
    have hbd := hbd_all r (by simpa using hr_mem) (lt_of_lt_of_le hr_lt (min_le_left _ _)).le
    rw [slope_def_field, sub_zero, Real.dist_eq, zero_smul, add_zero]; linarith
  have hxi : ∀ (i : Fin d) z, XiDifferentiableAt i u z ∧
      XiDeriv i u z = ZiDeriv i (YDeriv u) z - YDeriv (ZiDeriv i u) z :=
    fun i z ↦ ⟨(hdiff_eq i z).differentiableAt, (hdiff_eq i z).deriv⟩
  have hmax : max 1 θ < δ := max_lt (by linarith) (by linarith)
  obtain ⟨_, hY_reg, _, hZ_reg⟩ := (inIntrinsicHolder_iff_gt_max hθ hmax u).mp hu
  have hZY := step_Zi_of_one_lt hθ (by linarith : 1 < δ - θ) hY_reg
  have hYZ := fun i ↦ step_Y_of_theta_lt hθ (by linarith : θ < δ - 1) (hZ_reg i)
  have hZY_reg : ∀ i : Fin d, InIntrinsicHolder θ (δ - (1 + θ)) (ZiDeriv i (YDeriv u)) := fun i ↦ by
    simpa only [show δ - θ - 1 = δ - (1 + θ) by ring] using hZY.2.1 i
  have hYZ_reg : ∀ i : Fin d, InIntrinsicHolder θ (δ - (1 + θ)) (YDeriv (ZiDeriv i u)) := fun i ↦ by
    simpa only [show δ - 1 - θ = δ - (1 + θ) by ring] using (hYZ i).2.1
  have hXi_fun : ∀ i : Fin d, XiDeriv i u = ZiDeriv i (YDeriv u) - YDeriv (ZiDeriv i u) :=
    fun i ↦ funext fun z ↦ (hxi i z).2
  have hXi_reg : ∀ i : Fin d, InIntrinsicHolder θ (δ - (1 + θ)) (XiDeriv i u) :=
    fun i ↦ hXi_fun i ▸ inIntrinsicHolder_sub (hZY_reg i) (hYZ_reg i)
  have hXi_sem : ∀ i : Fin d, intrinsicHolderSeminorm θ (δ - (1 + θ)) (XiDeriv i u) ≤
      intrinsicHolderSeminorm θ (δ - (1 + θ)) (ZiDeriv i (YDeriv u)) +
        intrinsicHolderSeminorm θ (δ - (1 + θ)) (YDeriv (ZiDeriv i u)) := fun i ↦ by
    have h := intrinsicHolderSeminorm_add_le (hZY_reg i) (inIntrinsicHolder_smul (-1) (hYZ_reg i))
    rw [intrinsicHolderSeminorm_smul (-1) (hYZ_reg i), abs_neg, abs_one, one_mul,
      show ZiDeriv i (YDeriv u) + (-1 : ℝ) • YDeriv (ZiDeriv i u) = XiDeriv i u from
        funext fun z ↦ by simp [hXi_fun i, sub_eq_add_neg]] at h
    exact h
  exact ⟨hxi, hXi_reg, (Finset.sum_le_sum fun i _ ↦ hXi_sem i).trans
    (Finset.sum_add_distrib.le.trans ((add_le_add
      (by simpa only [show δ - θ - 1 = δ - (1 + θ) by ring] using hZY.2.2)
      (Finset.sum_le_sum fun i _ ↦
        by simpa only [show δ - 1 - θ = δ - (1 + θ) by ring] using (hYZ i).2.2)).trans
      (intrinsicHolderSeminorm_eq_gt_max hθ hmax u).symm.le))⟩

private lemma part1At_induction_aux {θ : ℝ} (hθ : 0 < θ) :
    ∀ (N : ℕ) (a : ℝ), 0 < a → Nat.ceil (a / (1 + θ)) ≤ N →
      ∀ {u : PhaseSpace d → ℝ}, InIntrinsicHolder θ a u → Part1At θ a u := by
  intro N; induction N with
  | zero =>
    intro a ha hk _ _
    exact absurd (lt_of_lt_of_le (Nat.ceil_pos.mpr (div_pos ha (by linarith))) hk) (Nat.lt_irrefl 0)
  | succ N ih =>
    intro a ha hk u hu
    have hPart_of_stepX :
        (∀ γ : Fin d → ℕ, (1 + θ) * (multiNorm γ : ℝ) < a →
          PartialXExists γ u ∧
            InIntrinsicHolder θ (a - (1 + θ) * (multiNorm γ : ℝ)) (partialX γ u) ∧
            intrinsicHolderSeminorm θ (a - (1 + θ) * (multiNorm γ : ℝ)) (partialX γ u) ≤
              intrinsicHolderSeminorm θ a u) → Part1At θ a u := by
      intro hX; rw [part1At_iff]; intro k γ β hdeg
      have hγ_lt : (1 + θ) * (multiNorm γ : ℝ) < a := by
        have : 0 ≤ θ * (k : ℝ) := by positivity
        have : 0 ≤ (multiNorm β : ℝ) := Nat.cast_nonneg _
        rw [homDeg_apply] at hdeg; linarith
      obtain ⟨hX_ex, hX_reg, hX_sem⟩ := hX γ hγ_lt
      have hβ_lt : (multiNorm β : ℝ) < a - (1 + θ) * (multiNorm γ : ℝ) := by
        have : 0 ≤ θ * (k : ℝ) := by positivity
        rw [homDeg_apply] at hdeg; linarith
      obtain ⟨hV_ex, hV_reg, hV_sem⟩ := partialVExists_of_inIntrinsicHolder hθ hX_reg hβ_lt
      have hk_lt : θ * (k : ℝ) < a - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) := by
        rw [homDeg_apply] at hdeg; linarith
      obtain ⟨hY_ex, hY_reg, hY_sem⟩ := iterYExists_of_inIntrinsicHolder hθ hV_reg hk_lt
      have heq_exp : a - (1 + θ) * (multiNorm γ : ℝ) - (multiNorm β : ℝ) - θ * (k : ℝ) =
          a - homDeg θ k γ β := by rw [homDeg_apply]; ring
      rw [heq_exp] at hY_reg hY_sem
      rw [show mixedDeriv k γ β u = iterYDeriv k (partialV β (partialX γ u)) from
        funext fun z ↦ mixedDeriv_apply k γ β u z]
      exact ⟨(mixedDerivExists_iff k γ β u).mpr ⟨hX_ex, hV_ex, hY_ex⟩, hY_reg,
        hY_sem.trans (hV_sem.trans hX_sem)⟩
    by_cases ha1 : a ≤ 1 + θ
    · refine hPart_of_stepX fun γ hγ ↦ ?_
      have hmn0 : multiNorm γ = 0 := by
        by_contra hne
        have : (1 : ℝ) ≤ (multiNorm γ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        nlinarith
      have hγ0 : γ = 0 := funext fun i ↦ by
        rw [multiNorm_apply, Finset.sum_eq_zero_iff] at hmn0; exact hmn0 i (Finset.mem_univ i)
      subst hγ0
      simp only [multiNorm_apply, Pi.zero_apply, Finset.sum_const_zero, Nat.cast_zero, mul_zero,
        sub_zero, partialX_zero_idx]
      exact ⟨partialXExists_zero u, hu, le_rfl⟩
    · have h1θ_a : 1 + θ < a := lt_of_not_ge ha1
      refine hPart_of_stepX fun γ hγ ↦ partialXExists_of_step hθ (fun {f δ} hδ hδ_a hf ↦ ?_) hu hγ
      have hIH_δ : ∀ {b : ℝ}, 0 < b → b ≤ δ - (1 + θ) → ∀ {g : PhaseSpace d → ℝ},
          InIntrinsicHolder θ b g → Part1At θ b g := by
        intro b hb hb_le g hg
        have hb_ceil : Nat.ceil (b / (1 + θ)) ≤ N := by
          have h1θ_pos : 0 < 1 + θ := by linarith
          have hlt : Nat.ceil (b / (1 + θ)) < Nat.ceil (a / (1 + θ)) := by
            by_contra hle; push Not at hle
            have hsub : b / (1 + θ) ≤ a / (1 + θ) - 1 := by
              rw [div_sub_one h1θ_pos.ne', div_le_div_iff_of_pos_right h1θ_pos]; linarith
            have := Nat.ceil_lt_add_one (div_pos hb h1θ_pos).le
            have := Nat.le_ceil (a / (1 + θ))
            have : (Nat.ceil (a / (1 + θ)) : ℝ) ≤ (Nat.ceil (b / (1 + θ)) : ℝ) :=
              Nat.cast_le.mpr hle
            linarith
          exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt hk)
        exact ih b hb hb_ceil hg
      obtain ⟨hxi, hXi_reg, hsum⟩ := step_Xi_of_IH hθ hδ hIH_δ hf
      exact ⟨fun i z ↦ (hxi i z).1, hXi_reg, hsum⟩

/-- Global mixed-derivative characterization (Part 1 of Theorem 2.6) for every $u \in C^\alpha$:
`Part1At θ α u` holds for all $\vartheta, \alpha > 0$. -/
theorem part1At_of_inIntrinsicHolder {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u) : Part1At θ α u :=
  part1At_induction_aux hθ (Nat.ceil (α / (1 + θ))) α hα le_rfl hu

/-- Section 4.2 (`\eqref{eq:comm_equal_deriv_x}`): for any $\alpha > 1 + \vartheta$ and
$u \in C^\alpha$, $\partial_{x_i} u$ exists everywhere and equals the commutator
$[Z_i, Y] u = Z_i (Y u) - Y (Z_i u)$. -/
theorem XiDeriv_eq_commutator {θ α : ℝ} (hθ : 0 < θ) (hα : 1 + θ < α)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u) (i : Fin d) (z : PhaseSpace d) :
    XiDifferentiableAt i u z ∧ XiDeriv i u z = ZiDeriv i (YDeriv u) z - YDeriv (ZiDeriv i u) z :=
  (step_Xi_of_IH hθ hα (fun {_} ha _ {_} hg ↦ part1At_of_inIntrinsicHolder hθ ha hg) hu).1 i z

/-! ### 3. Main Results: Theorem 2.6 (`th:main`), Remark 2.7, and Remark 2.8 -/

/-- Theorem 2.6 (`th:main`, Part 1, `\eqref{eq:maintheorem_part1_global}`): for any $\vartheta,
\alpha > 0$, $u \in C^\alpha$, and $(k, \gamma, \beta)$ with $\vartheta k + (1 + \vartheta)
|\gamma| + |\beta| < \alpha$, the mixed derivative $Y^k \partial_v^\beta \partial_x^\gamma u$
exists, belongs to $C^{\alpha - \vartheta k - (1 + \vartheta)|\gamma| - |\beta|}$, and has
seminorm bounded by $\|u\|_{C^\alpha}$. -/
theorem intrinsicHolder_characterization {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    {u : PhaseSpace d → ℝ} (hu : InIntrinsicHolder θ α u)
    (k : ℕ) (γ β : Fin d → ℕ) (hdeg : homDeg θ k γ β < α) :
    MixedDerivExists k γ β u ∧
      InIntrinsicHolder θ (α - homDeg θ k γ β) (mixedDeriv k γ β u) ∧
      intrinsicHolderSeminorm θ (α - homDeg θ k γ β) (mixedDeriv k γ β u) ≤
        intrinsicHolderSeminorm θ α u :=
  (part1At_iff θ α u).mp (part1At_of_inIntrinsicHolder hθ hα hu) k γ β hdeg

/-- Theorem 2.6 (`th:main`, Part 2, `\eqref{eq:estim_tay_n}`): for any $\vartheta, \alpha > 0$,
there exists $c > 0$ depending only on $d, \vartheta, \alpha$ such that
$|u(z) - T_\alpha u(z_0; z)| \le c \|u\|_{C^\alpha} \|z_0^{-1} \circ z\|^\alpha$ for all
$u \in C^\alpha$ and $z_0, z \in \mathbb{G}(\mathbb{R}^d)$. -/
theorem intrinsicTaylor_bound {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α) :
    ∃ c > 0, ∀ {u : PhaseSpace d → ℝ}, InIntrinsicHolder θ α u →
      ∀ z₀ z : PhaseSpace d,
        |u z - intrinsicTaylorPoly θ α u z₀ z| ≤
          c * intrinsicHolderSeminorm θ α u * quasiDist θ z z₀ ^ α := by
  obtain ⟨c, hc, hbd⟩ := intrinsicTaylor_of_part1 (d := d) hθ hα
  exact ⟨c, hc, fun {u} hu z₀ z ↦ hbd hu (part1At_of_inIntrinsicHolder hθ hα hu) z₀ z⟩

/-- Remark 2.7 (`rcaa`): when $0 < \alpha \le \min(1, \vartheta)$, the intrinsic Taylor bound
reduces to $|u(z) - u(z_0)| \le c \|u\|_{C^\alpha} \|z_0^{-1} \circ z\|^\alpha$. -/
theorem intrinsicTaylor_bound_le_min {θ α : ℝ} (hθ : 0 < θ) (hα : 0 < α)
    (hmin : α ≤ min 1 θ) :
    ∃ c > 0, ∀ {u : PhaseSpace d → ℝ}, InIntrinsicHolder θ α u →
      ∀ z₀ z : PhaseSpace d,
        |u z - u z₀| ≤ c * intrinsicHolderSeminorm θ α u * quasiDist θ z z₀ ^ α := by
  obtain ⟨c, hc, hbd⟩ := intrinsicTaylor_bound (d := d) hθ hα
  refine ⟨c, hc, fun {u} hu z₀ z ↦ ?_⟩
  have hT : intrinsicTaylorPoly θ α u z₀ z = u z₀ := by
    rw [intrinsicTaylorPoly_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, hα⟩ h]
    have hk0 : 0 ∈ Finset.range (Nat.floor (α / θ) + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
    have hγ0 : (0 : Fin d → ℕ) ∈
        Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor (α / (1 + θ)) + 1)) :=
      Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (Nat.succ_pos _)
    have hβ0 : (0 : Fin d → ℕ) ∈
        Fintype.piFinset (fun _ : Fin d ↦ Finset.range (Nat.floor α + 1)) :=
      Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_range.mpr (Nat.succ_pos _)
    have hzero : ∀ (k : ℕ) (γ β : Fin d → ℕ), (k ≠ 0 ∨ γ ≠ 0 ∨ β ≠ 0) →
        ¬ homDeg θ k γ β < α := fun k γ β hne hlt ↦ by
      rw [homDeg_apply] at hlt
      rcases hne with hk | hγ | hβ
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
        have : 0 ≤ (1 + θ) * (multiNorm γ : ℝ) + (multiNorm β : ℝ) := by positivity
        nlinarith [min_le_right 1 θ]
      · have := one_le_multiNorm_of_ne hγ
        have : 0 ≤ θ * (k : ℝ) + (multiNorm β : ℝ) := by positivity
        nlinarith [min_le_right 1 θ]
      · have := one_le_multiNorm_of_ne hβ
        have : 0 ≤ θ * (k : ℝ) + (1 + θ) * (multiNorm γ : ℝ) := by positivity
        linarith [min_le_left 1 θ]
    rw [Finset.sum_eq_single 0 (fun k _ hk ↦ Finset.sum_eq_zero fun γ _ ↦ Finset.sum_eq_zero
        fun β _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hzero k γ β (Or.inl hk)))
        (fun h ↦ absurd hk0 h),
      Finset.sum_eq_single 0 (fun γ _ hγ ↦ Finset.sum_eq_zero fun β _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (hzero 0 γ β (Or.inr (Or.inl hγ))))
        (fun h ↦ absurd hγ0 h),
      Finset.sum_eq_single 0 (fun β _ hβ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (hzero 0 0 β (Or.inr (Or.inr hβ))))
        (fun h ↦ absurd hβ0 h)]
    have hdeg0 : homDeg θ 0 (0 : Fin d → ℕ) 0 = 0 := by simp [homDeg_apply, multiNorm_apply]
    have hmp0 : ∀ x : VecSpace d, multiPow x 0 = 1 := fun x ↦ by simp [multiPow_apply]
    have hmf0 : (multiFactorial (0 : Fin d → ℕ) : ℝ) = 1 := by simp [multiFactorial_apply]
    rw [hdeg0, ite_eq_left_iff.mpr fun h ↦ absurd hα h, mixedDeriv_apply, iterYDeriv_zero,
      partialV_zero_idx, partialX_zero_idx, hmf0, hmp0, hmp0]; simp
  rw [← hT]; exact hbd hu z₀ z

end Papers.arxiv_2309_16350
