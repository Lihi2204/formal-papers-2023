module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pickard, Can Chen, Cooper Stansbury,
   Amit Surana, Anthony M. Bloch, Indika Rajapakse, "Kronecker Product of Tensors and
   Hypergraphs: Structure and Dynamics", arXiv:2305.03875v4, https://arxiv.org/abs/2305.03875,
   DOI: https://doi.org/10.1137/23m1592547. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03875.OdecoAndContDynamics

/-!
# Discrete-Time Homogeneous Polynomial and Hypergraph Dynamics

Formalization of discrete-time homogeneous polynomial and hypergraph dynamical systems
(`main.tex:645–653`, Section 3.1.2, Definition 3.4 Part 2) and the complete discrete-time modal
stability, basin-of-attraction, divergence, linear (`k = 2`), and fixed-point theory for
orthogonally decomposable (`odeco`) tensors (`main.tex:672–685`, Property 3.2,
`\label{property: D stability}`) from Pickard, Chen, Stansbury, Surana, Bloch, and Rajapakse,
*Kronecker Product of Tensors and Hypergraphs: Structure and Dynamics* (`arXiv:2305.03875v4`).

## Main declarations

- **Discrete-time tensor and hypergraph iterations (`main.tex:645–653`)**:
  `discDynStep`, `discDynStep_def`, `discDynStep_apply`, `discDynIter`, `discDynIter_def`,
  `discDynIter_zero`, `discDynIter_succ`, `discDynStep_zero_right`, `discDynIter_zero_init`,
  `hypergraphDiscIter`, `hypergraphDiscIter_def`, `hypergraphDiscIter_zero`,
  `hypergraphDiscIter_succ`.
- **Exact modal step and closed-form modal iteration (`main.tex:672–680, 685`)**:
  `modal_discDynStep_odecoTensor`, `abs_modal_discDynIter_odecoTensor`,
  `modal_discDynIter_odecoTensor_two`.
- **Nonlinear (`3 ≤ k`) trajectory boundedness, convergence, divergence, and local attraction
  (`main.tex:672–680`)**:
  `isBounded_discDynIter_odecoTensor_iff`, `isBounded_discDynIter_odecoTensor_iff_abs_rpow`,
  `isBounded_discDynIter_odecoTensor_iff_pow`, `tendsto_zero_discDynIter_odecoTensor_iff`,
  `tendsto_zero_discDynIter_odecoTensor_iff_abs_rpow`,
  `tendsto_zero_discDynIter_odecoTensor_iff_pow`,
  `tendsto_norm_atTop_discDynIter_odecoTensor_iff`,
  `tendsto_norm_atTop_discDynIter_odecoTensor_iff_abs_rpow`,
  `tendsto_norm_atTop_discDynIter_odecoTensor_iff_pow`,
  `exists_ball_tendsto_zero_discDynIter_odecoTensor`.
- **Linear (`k = 2`) graph/matrix discrete-time stability (`main.tex:685`)**:
  `isBounded_discDynIter_odecoTensor_two_iff`, `tendsto_zero_discDynIter_odecoTensor_two_iff`,
  `tendsto_norm_atTop_discDynIter_odecoTensor_two_iff`.
- **Fixed-point classification, general `3 ≤ k` nonzero fixed-point instability, and `k = 2`
  equilibrium shift invariance (`main.tex:681, 685`)**:
  `discDynStep_odecoTensor_eq_self_iff`,
  `unstable_of_ne_zero_fixedPoint_discDynStep_odecoTensor`,
  `erratum3c_disc_nonzero_fixedPoint_counterexample`,
  `discDynIter_odecoTensor_two_sub_eq`.

## Source correspondence

- `main.tex`, Section 3.1.2, Definition 3.4
  (`\label{def: hg dynamics}`, `main.tex:645–653`): discrete-time recurrence
  `x(t + 1) = 𝒜(H) x(t)^{k - 1}` and its general tensor counterpart `x(t + 1) = T x(t)^{k - 1}`.
- `main.tex`, Section 3.1.2, Property 3.2
  (`\label{property: D stability}`, `main.tex:672–685`): discrete-time modal stability,
  asymptotic convergence, and divergence criteria for `odeco` tensors, together with the linear
  `k = 2` graph specialization (`main.tex:685`). See `README.md` (`## Formalization Notes`) for
  statement precision notes and counterexamples.
-/

public section

open Filter Metric Set Topology Hypermatrix Hypergraph
open scoped Finset

namespace Papers.arxiv_2305_03875

/-! ### Section 1: Discrete-Time Homogeneous Polynomial and Hypergraph Iterations -/

section DiscreteTimeDefs
variable {k : ℕ} {V : Type*} [Fintype V]

/-- Single discrete-time polynomial update `x ↦ T x^{k-1}` on `V → ℝ`. -/
def discDynStep (T : Hypermatrix k V ℝ) (x : V → ℝ) : V → ℝ := Hypermatrix.contract T x
/-- Definitional unfolding of `discDynStep` as tensor contraction `Hypermatrix.contract T x`. -/
theorem discDynStep_def (T : Hypermatrix k V ℝ) (x : V → ℝ) :
    discDynStep T x = Hypermatrix.contract T x := by rfl
/-- Coordinatewise evaluation of `discDynStep T x` at vertex `i`. -/
@[simp, grind =] theorem discDynStep_apply (T : Hypermatrix k V ℝ) (x : V → ℝ) (i : V) :
    discDynStep T x i = Hypermatrix.contract T x i := by rfl

/-- `t`-step discrete-time trajectory of `x(t + 1) = T x(t)^{k-1}` starting from `x₀`. -/
def discDynIter (T : Hypermatrix k V ℝ) (x₀ : V → ℝ) (t : ℕ) : V → ℝ := (discDynStep T)^[t] x₀
/-- Definitional unfolding of `discDynIter` via function iteration `(discDynStep T)^[t] x₀`. -/
theorem discDynIter_def (T : Hypermatrix k V ℝ) (x₀ : V → ℝ) (t : ℕ) :
    discDynIter T x₀ t = (discDynStep T)^[t] x₀ := by rfl
/-- At discrete time `t = 0`, `discDynIter T x₀ 0` equals the initial state `x₀`. -/
@[simp, grind =] theorem discDynIter_zero (T : Hypermatrix k V ℝ) (x₀ : V → ℝ) :
    discDynIter T x₀ 0 = x₀ := by rfl
/-- One-step recurrence `x(t + 1) = T x(t)^{k-1}` for `discDynIter`. -/
@[simp, grind =] theorem discDynIter_succ (T : Hypermatrix k V ℝ) (x₀ : V → ℝ) (t : ℕ) :
    discDynIter T x₀ (t + 1) = discDynStep T (discDynIter T x₀ t) := by
  exact Function.iterate_succ_apply' (discDynStep T) t x₀

/-- For `2 ≤ k`, the origin `0` is a fixed point of `discDynStep T`. -/
@[simp] theorem discDynStep_zero_right (hk : 2 ≤ k) (T : Hypermatrix k V ℝ) :
    discDynStep T (0 : V → ℝ) = 0 := by
  rw [discDynStep_def, ← contDynRHS_def, contDynRHS_zero_right hk]

/-- For `2 ≤ k`, the discrete-time trajectory starting at `0` remains identically `0`. -/
@[simp] theorem discDynIter_zero_init (hk : 2 ≤ k) (T : Hypermatrix k V ℝ) (t : ℕ) :
    discDynIter T (0 : V → ℝ) t = 0 := by
  induction t with
  | zero => rfl
  | succ n ih => rw [discDynIter_succ, ih, discDynStep_zero_right hk]

/-- Discrete-time state trajectory `x(t + 1) = 𝒜(H) x(t)^{k-1}` of a hypergraph `H`. -/
noncomputable def hypergraphDiscIter (k : ℕ) (H : Hypergraph V) (x₀ : V → ℝ) (t : ℕ) : V → ℝ :=
  discDynIter (H.adjTensor k) x₀ t
/-- Definitional unfolding of `hypergraphDiscIter` via `discDynIter (H.adjTensor k)`. -/
theorem hypergraphDiscIter_def (k : ℕ) (H : Hypergraph V) (x₀ : V → ℝ) (t : ℕ) :
    hypergraphDiscIter k H x₀ t = discDynIter (H.adjTensor k) x₀ t := by rfl
/-- Initial condition `hypergraphDiscIter k H x₀ 0 = x₀` at `t = 0`. -/
@[simp, grind =] theorem hypergraphDiscIter_zero (k : ℕ) (H : Hypergraph V) (x₀ : V → ℝ) :
    hypergraphDiscIter k H x₀ 0 = x₀ := by rfl
/-- One-step recurrence for the discrete-time hypergraph trajectory `hypergraphDiscIter`. -/
@[simp, grind =] theorem hypergraphDiscIter_succ (k : ℕ) (H : Hypergraph V) (x₀ : V → ℝ) (t : ℕ) :
    hypergraphDiscIter k H x₀ (t + 1) =
      discDynStep (H.adjTensor k) (hypergraphDiscIter k H x₀ t) := by
  exact discDynIter_succ _ x₀ t
end DiscreteTimeDefs

/-! ### Section 2: Modal Decoupling and Closed-Form Iteration for `odecoTensor` -/

section ModalIteration

variable {k : ℕ} {V : Type*} [Fintype V]

/-- Modal one-step relation `⟨u_j, discDynStep (odecoTensor lam u) x⟩ = lam j * ⟨u_j, x⟩ ^ (k - 1)`
for `1 ≤ k` and an orthonormal vector basis `u`. -/
theorem modal_discDynStep_odecoTensor (hk : 1 ≤ k) {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u)
    (lam : V → ℝ) (x : V → ℝ) (j : V) :
    (∑ v : V, u j v * discDynStep (odecoTensor (k := k) lam u) x v) =
      lam j * (∑ v : V, u j v * x v) ^ (k - 1) := by
  rw [discDynStep_def]
  exact modal_contract_odecoTensor hk hu lam x j

/-- Closed-form modal magnitude along discrete-time `odecoTensor` iteration for `3 ≤ k`:
`|⟨u_j, x(t)⟩| = (|⟨u_j, x₀⟩| * |lam j|^{1/(k-2)})^{(k-1)^t} * (|lam j|^{1/(k-2)})⁻¹` when
`lam j ≠ 0`, and `0` for `t ≥ 1` when `lam j = 0`. -/
theorem abs_modal_discDynIter_odecoTensor (hk : 3 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) (j : V) (t : ℕ) :
    |∑ v : V, u j v * discDynIter (odecoTensor (k := k) lam u) x₀ t v| =
      if lam j = 0 then (if t = 0 then |∑ v : V, u j v * x₀ v| else 0)
      else (|∑ v : V, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2))) ^ ((k - 1) ^ t) *
        (|lam j| ^ (1 / ((k : ℝ) - 2)))⁻¹ := by
  have hk1 : 1 ≤ k := by omega
  have hkm2_pos : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk2_ne : (k : ℝ) - 2 ≠ 0 := hkm2_pos.ne'
  by_cases hlam0 : lam j = 0
  · simp only [hlam0, ↓reduceIte]
    induction t with
    | zero => simp
    | succ n _ =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, discDynIter_succ,
        modal_discDynStep_odecoTensor hk1 hu, hlam0, zero_mul, abs_zero]
  · simp only [hlam0, ↓reduceIte]
    set s : ℝ := |lam j| ^ (1 / ((k : ℝ) - 2))
    have hs_pos : 0 < s := Real.rpow_pos_of_pos (abs_pos.mpr hlam0) _
    have hs_pow : s ^ (k - 2) = |lam j| := by
      dsimp [s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_sub (by omega),
        Nat.cast_ofNat, one_div_mul_cancel hk2_ne, Real.rpow_one]
    induction t with
    | zero =>
      simp only [discDynIter_zero, pow_zero, pow_one, mul_inv_cancel_right₀ hs_pos.ne']
    | succ n ih =>
      rw [discDynIter_succ, modal_discDynStep_odecoTensor hk1 hu, abs_mul, abs_pow, ih, mul_pow,
        ← pow_mul, ← pow_succ, inv_pow, show k - 1 = (k - 2) + 1 by omega]
      rw [pow_succ' s (k - 2), ← hs_pow]
      field_simp [hs_pos.ne']

/-- Exact modal formula `⟨u_j, x(t)⟩ = (lam j)^t * ⟨u_j, x₀⟩` for linear (`k = 2`) discrete-time
`odecoTensor` iteration. -/
theorem modal_discDynIter_odecoTensor_two {u : V → V → ℝ} (hu : IsOrthonormalVecBasis u)
    (lam : V → ℝ) (x₀ : V → ℝ) (j : V) (t : ℕ) :
    (∑ v : V, u j v * discDynIter (odecoTensor (k := 2) lam u) x₀ t v) =
      (lam j) ^ t * (∑ v : V, u j v * x₀ v) := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [discDynIter_succ, modal_discDynStep_odecoTensor (by decide) hu, ih]
    simp [pow_succ', mul_assoc]

end ModalIteration

/-! ### Section 3: Nonlinear (`3 ≤ k`) Trajectory Stability, Basin of Attraction, and Divergence
(`main.tex:672–683`, Property 3.2) -/

section NonlinearStability

variable {k : ℕ} {V : Type*} [Fintype V]

private lemma nat_le_pow_two_sub_one (hk : 3 ≤ k) (t : ℕ) : t ≤ (k - 1) ^ t := by
  have hk2 : 2 ≤ k - 1 := by omega
  have h2t : t ≤ 2 ^ t := by
    induction t with
    | zero => decide
    | succ n ih =>
      calc n + 1 ≤ 2 ^ n + 1 := Nat.add_le_add_right ih 1
        _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add_left Nat.one_le_two_pow _
        _ = 2 ^ (n + 1) := by ring
  exact h2t.trans (Nat.pow_le_pow_left hk2 t)

private lemma tendsto_abs_modal_zero_of_lt_one (hk : 3 ≤ k) {lam α₀ : ℝ}
    (hlt : |α₀| * |lam| ^ (1 / ((k : ℝ) - 2)) < 1) :
    Tendsto (fun t : ℕ ↦
      (|α₀| * |lam| ^ (1 / ((k : ℝ) - 2))) ^ ((k - 1) ^ t) *
        (|lam| ^ (1 / ((k : ℝ) - 2)))⁻¹) atTop (𝓝 0) := by
  set r : ℝ := |α₀| * |lam| ^ (1 / ((k : ℝ) - 2))
  set s : ℝ := |lam| ^ (1 / ((k : ℝ) - 2))
  have hr0 : 0 ≤ r := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hpow_le (t : ℕ) : r ^ ((k - 1) ^ t) ≤ r ^ t :=
    pow_le_pow_of_le_one hr0 hlt.le (nat_le_pow_two_sub_one hk t)
  have hr_atTop : Tendsto (fun t : ℕ ↦ r ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hlt
  have hsq : Tendsto (fun t : ℕ ↦ r ^ ((k - 1) ^ t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_atTop
      (fun t ↦ pow_nonneg hr0 _) hpow_le
  simpa using hsq.mul_const s⁻¹

/-- Discrete-time trajectory boundedness characterization (`3 ≤ k`) with explicit zero-eigenvalue
disjunct: `discDynIter (odecoTensor lam u) x₀` has bounded range iff every mode `j` satisfies
`lam j = 0 ∨ |∑ v, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2)) ≤ 1`. -/
theorem isBounded_discDynIter_odecoTensor_iff (hk : 3 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) :
    Bornology.IsBounded (Set.range (discDynIter (odecoTensor (k := k) lam u) x₀)) ↔
      ∀ j : V, lam j = 0 ∨
        |∑ v : V, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2)) ≤ 1 := by
  refine ⟨fun hbdd j ↦ ?_, fun hall ↦ ?_⟩
  · by_cases hlam0 : lam j = 0
    · exact Or.inl hlam0
    · right
      by_contra hgt; push Not at hgt
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
      set r : ℝ := |∑ v : V, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2))
      set s : ℝ := |lam j| ^ (1 / ((k : ℝ) - 2))
      have hs_pos : 0 < s := Real.rpow_pos_of_pos (abs_pos.mpr hlam0) _
      have hlim_pow : Tendsto (fun t : ℕ ↦ r ^ ((k - 1) ^ t)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hgt).comp
          (tendsto_atTop_mono (nat_le_pow_two_sub_one hk) tendsto_id)
      have hlim_mod : Tendsto (fun t : ℕ ↦ r ^ ((k - 1) ^ t) * s⁻¹) atTop atTop :=
        hlim_pow.atTop_mul_const (inv_pos.mpr hs_pos)
      obtain ⟨t, ht⟩ :=
        (Filter.tendsto_atTop.mp hlim_mod ((max R 0 + 1) * ∑ v : V, |u j v|)).exists
      have hmem := mem_closedBall_zero_iff.mp (hR ⟨t, rfl⟩)
      have hmod := abs_modal_le_sum_abs_mul_norm (u j)
        (discDynIter (odecoTensor (k := k) lam u) x₀ t)
      rw [abs_modal_discDynIter_odecoTensor hk hu, ite_eq_right_iff.mpr fun h ↦ absurd h hlam0]
        at hmod
      have hle_R : (∑ v : V, |u j v|) * ‖discDynIter (odecoTensor (k := k) lam u) x₀ t‖ ≤
          (∑ v : V, |u j v|) * max R 0 :=
        mul_le_mul_of_nonneg_left (hmem.trans (le_max_left R 0)) (hu.sum_abs_pos j).le
      nlinarith [hu.sum_abs_pos j]
  · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ?_
    let M : ℝ := Real.sqrt (∑ j : V,
      max (|∑ v : V, u j v * x₀ v|) (|lam j| ^ (1 / ((k : ℝ) - 2)))⁻¹ ^ 2)
    refine ⟨M, ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [mem_closedBall_zero_iff]
    have hsq : ‖discDynIter (odecoTensor (k := k) lam u) x₀ t‖ ^ 2 ≤ M ^ 2 := by
      calc ‖discDynIter (odecoTensor (k := k) lam u) x₀ t‖ ^ 2
          ≤ ∑ v : V, (discDynIter (odecoTensor (k := k) lam u) x₀ t v) ^ 2 :=
              norm_pi_sq_le_sum_sq _
        _ = ∑ j : V, (∑ v : V, u j v * discDynIter (odecoTensor (k := k) lam u) x₀ t v) ^ 2 :=
              hu.parseval _
        _ ≤ ∑ j : V, max (|∑ v : V, u j v * x₀ v|) (|lam j| ^ (1 / ((k : ℝ) - 2)))⁻¹ ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [← sq_abs, abs_modal_discDynIter_odecoTensor hk hu]
              rcases hall j with hlam0 | hle
              · simp only [hlam0, ↓reduceIte]
                split_ifs
                · exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
                · simp
              · by_cases hlam0 : lam j = 0
                · simp only [hlam0, ↓reduceIte]
                  split_ifs
                  · exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
                  · simp
                · simp only [hlam0, ↓reduceIte]
                  set r : ℝ := |∑ v : V, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2))
                  set s : ℝ := |lam j| ^ (1 / ((k : ℝ) - 2))
                  have hr0 : 0 ≤ r := mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
                  have hs_inv : 0 ≤ s⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg (abs_nonneg _) _)
                  have hle_max : r ^ ((k - 1) ^ t) * s⁻¹ ≤
                      max (|∑ v : V, u j v * x₀ v|) s⁻¹ :=
                    (mul_le_of_le_one_left hs_inv (pow_le_one₀ hr0 hle)).trans (le_max_right _ _)
                  exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr0 _) hs_inv) hle_max 2
        _ = M ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _)))

/-- Discrete-time asymptotic convergence characterization (`3 ≤ k`) with explicit zero-eigenvalue
disjunct: `discDynIter (odecoTensor lam u) x₀` converges to `0` as `t → ∞` iff every mode `j`
satisfies `lam j = 0 ∨ |∑ v, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2)) < 1`. -/
theorem tendsto_zero_discDynIter_odecoTensor_iff (hk : 3 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) :
    Tendsto (discDynIter (odecoTensor (k := k) lam u) x₀) atTop (𝓝 0) ↔
      ∀ j : V, lam j = 0 ∨
        |∑ v : V, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2)) < 1 := by
  refine ⟨fun hlim j ↦ ?_, fun hall ↦ tendsto_pi_nhds.mpr fun v ↦ ?_⟩
  · by_cases hlam0 : lam j = 0
    · exact Or.inl hlam0
    · right
      have hmod_lim : Tendsto (fun t : ℕ ↦
          |∑ v : V, u j v * discDynIter (odecoTensor (k := k) lam u) x₀ t v|) atTop (𝓝 0) := by
        have hc : Continuous (fun y : V → ℝ ↦ |∑ v : V, u j v * y v|) := by fun_prop
        simpa only [Function.comp_def, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
          abs_zero] using (hc.tendsto 0).comp hlim
      by_contra hge; push Not at hge
      set s : ℝ := |lam j| ^ (1 / ((k : ℝ) - 2))
      have hs_pos : 0 < s := Real.rpow_pos_of_pos (abs_pos.mpr hlam0) _
      have hlow (t : ℕ) : s⁻¹ ≤
          |∑ v : V, u j v * discDynIter (odecoTensor (k := k) lam u) x₀ t v| := by
        rw [abs_modal_discDynIter_odecoTensor hk hu, ite_eq_right_iff.mpr fun h ↦ absurd h hlam0]
        exact le_mul_of_one_le_left (inv_pos.mpr hs_pos).le (one_le_pow₀ hge)
      obtain ⟨t, hlt⟩ := (Metric.tendsto_nhds.mp hmod_lim s⁻¹ (inv_pos.mpr hs_pos)).exists
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hlt
      linarith [hlow t]
  · have hmod_zero (j : V) : Tendsto (fun t : ℕ ↦
        ∑ w : V, u j w * discDynIter (odecoTensor (k := k) lam u) x₀ t w) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      simp_rw [Real.norm_eq_abs, abs_modal_discDynIter_odecoTensor hk hu]
      rcases hall j with hlam0 | hlt
      · simp only [hlam0, ↓reduceIte]
        exact tendsto_const_nhds.congr' (by
          filter_upwards [eventually_ge_atTop 1] with t ht
          simp [show t ≠ 0 by omega])
      · by_cases hlam0 : lam j = 0
        · simp only [hlam0, ↓reduceIte]
          exact tendsto_const_nhds.congr' (by
            filter_upwards [eventually_ge_atTop 1] with t ht
            simp [show t ≠ 0 by omega])
        · simp only [hlam0, ↓reduceIte]
          exact tendsto_abs_modal_zero_of_lt_one hk hlt
    have hexp (t : ℕ) : discDynIter (odecoTensor (k := k) lam u) x₀ t v =
        ∑ j : V, (∑ w : V, u j w * discDynIter (odecoTensor (k := k) lam u) x₀ t w) * u j v := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun (hu.expand (discDynIter (odecoTensor (k := k) lam u) x₀ t)) v
    simp_rw [hexp]
    have hpi : Tendsto (fun t : ℕ ↦ fun j : V ↦
        ∑ w : V, u j w * discDynIter (odecoTensor (k := k) lam u) x₀ t w) atTop (𝓝 0) :=
      tendsto_pi_nhds.mpr hmod_zero
    have hlin : Continuous (fun y : V → ℝ ↦ ∑ j : V, y j * u j v) := by fun_prop
    simpa only [Function.comp_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero] using
      (hlin.tendsto 0).comp hpi

/-- Discrete-time norm divergence characterization (`3 ≤ k`) with explicit nonzero-eigenvalue
conjunct: `‖discDynIter (odecoTensor lam u) x₀ t‖ → ∞` iff some mode `j` satisfies
`lam j ≠ 0 ∧ 1 < |∑ v, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2))`. -/
theorem tendsto_norm_atTop_discDynIter_odecoTensor_iff (hk : 3 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) :
    Tendsto (fun t : ℕ ↦ ‖discDynIter (odecoTensor (k := k) lam u) x₀ t‖) atTop atTop ↔
      ∃ j : V, lam j ≠ 0 ∧
        1 < |∑ v : V, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2)) := by
  refine ⟨fun hlim ↦ ?_, ?_⟩
  · by_contra hno; push Not at hno
    have hbdd := (isBounded_discDynIter_odecoTensor_iff hk hu lam x₀).mpr fun j ↦ by
      by_cases h0 : lam j = 0
      · exact Or.inl h0
      · exact Or.inr (hno j h0)
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
    obtain ⟨t, ht⟩ := (Filter.tendsto_atTop.mp hlim (R + 1)).exists
    have hmem := mem_closedBall_zero_iff.mp (hR ⟨t, rfl⟩)
    linarith
  · rintro ⟨j, hlam0, hgt⟩
    set r : ℝ := |∑ v : V, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2))
    set s : ℝ := |lam j| ^ (1 / ((k : ℝ) - 2))
    have hs_pos : 0 < s := Real.rpow_pos_of_pos (abs_pos.mpr hlam0) _
    have hlim_mod : Tendsto (fun t : ℕ ↦ r ^ ((k - 1) ^ t) * s⁻¹) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt hgt).comp
        (tendsto_atTop_mono (nat_le_pow_two_sub_one hk) tendsto_id)).atTop_mul_const
        (inv_pos.mpr hs_pos)
    refine Filter.tendsto_atTop.mpr fun R ↦ ?_
    filter_upwards [Filter.tendsto_atTop.mp hlim_mod (max R 0 * ∑ v : V, |u j v|)] with t ht
    have hmod := abs_modal_le_sum_abs_mul_norm (u j)
      (discDynIter (odecoTensor (k := k) lam u) x₀ t)
    rw [abs_modal_discDynIter_odecoTensor hk hu, ite_eq_right_iff.mpr fun h ↦ absurd h hlam0]
      at hmod
    have hle1 : (∑ v : V, |u j v|) * max R 0 ≤
        (∑ v : V, |u j v|) * ‖discDynIter (odecoTensor (k := k) lam u) x₀ t‖ :=
      (mul_comm _ _).trans_le (ht.trans hmod)
    exact (le_max_left R 0).trans (le_of_mul_le_mul_left hle1 (hu.sum_abs_pos j))

private lemma abs_mul_rpow_pow_sub_two (hk : 3 ≤ k) (lam α : ℝ) :
    (|α| * |lam| ^ (1 / ((k : ℝ) - 2))) ^ (k - 2) = |lam * α ^ (k - 2)| := by
  have hk2_ne : (k : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [mul_pow, abs_mul, abs_pow, ← Real.rpow_natCast (|lam| ^ _),
    ← Real.rpow_mul (abs_nonneg lam), Nat.cast_sub (by omega), Nat.cast_ofNat,
    one_div_mul_cancel hk2_ne, Real.rpow_one, mul_comm]

private lemma zero_rpow_one_div_sub_two (hk : 3 ≤ k) :
    (0 : ℝ) ^ (1 / ((k : ℝ) - 2)) = 0 := by
  apply Real.zero_rpow
  have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact one_div_ne_zero (by linarith)

/- First item of Property 3.2 (`main.tex:677`) in unconditional fractional-power form. -/
/-- Unconditional fractional-power boundedness characterization (`3 ≤ k`):
`discDynIter (odecoTensor lam u) x₀` is bounded iff
`|∑ v, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2)) ≤ 1` for every mode `j`. -/
theorem isBounded_discDynIter_odecoTensor_iff_abs_rpow (hk : 3 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) :
    Bornology.IsBounded (Set.range (discDynIter (odecoTensor (k := k) lam u) x₀)) ↔
      ∀ j : V, |∑ v : V, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2)) ≤ 1 := by
  rw [isBounded_discDynIter_odecoTensor_iff hk hu lam x₀]
  refine forall_congr' fun j ↦ ⟨fun h ↦ h.elim (fun h0 ↦ ?_) id, Or.inr⟩
  rw [h0, abs_zero, zero_rpow_one_div_sub_two hk, mul_zero]; norm_num

/-- Polynomial-power boundedness characterization (`3 ≤ k`): `discDynIter (odecoTensor lam u) x₀`
is bounded iff `|lam j * (∑ v, u j v * x₀ v) ^ (k - 2)| ≤ 1` for every mode `j`. -/
theorem isBounded_discDynIter_odecoTensor_iff_pow (hk : 3 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) :
    Bornology.IsBounded (Set.range (discDynIter (odecoTensor (k := k) lam u) x₀)) ↔
      ∀ j : V, |lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2)| ≤ 1 := by
  rw [isBounded_discDynIter_odecoTensor_iff_abs_rpow hk hu lam x₀]
  refine forall_congr' fun j ↦ ?_
  rw [← abs_mul_rpow_pow_sub_two hk, pow_le_one_iff_of_nonneg
    (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)) (by omega : k - 2 ≠ 0)]

/- Second item of Property 3.2 (`main.tex:678`) in unconditional fractional-power form. -/
/-- Unconditional fractional-power convergence characterization (`3 ≤ k`):
`discDynIter (odecoTensor lam u) x₀` converges to `0` iff
`|∑ v, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2)) < 1` for every mode `j`. -/
theorem tendsto_zero_discDynIter_odecoTensor_iff_abs_rpow (hk : 3 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) :
    Tendsto (discDynIter (odecoTensor (k := k) lam u) x₀) atTop (𝓝 0) ↔
      ∀ j : V, |∑ v : V, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2)) < 1 := by
  rw [tendsto_zero_discDynIter_odecoTensor_iff hk hu lam x₀]
  refine forall_congr' fun j ↦ ⟨fun h ↦ h.elim (fun h0 ↦ ?_) id, Or.inr⟩
  rw [h0, abs_zero, zero_rpow_one_div_sub_two hk, mul_zero]; norm_num

/-- Polynomial-power convergence characterization (`3 ≤ k`): `discDynIter (odecoTensor lam u) x₀`
converges to `0` iff `|lam j * (∑ v, u j v * x₀ v) ^ (k - 2)| < 1` for every mode `j`. -/
theorem tendsto_zero_discDynIter_odecoTensor_iff_pow (hk : 3 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) :
    Tendsto (discDynIter (odecoTensor (k := k) lam u) x₀) atTop (𝓝 0) ↔
      ∀ j : V, |lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2)| < 1 := by
  rw [tendsto_zero_discDynIter_odecoTensor_iff_abs_rpow hk hu lam x₀]
  refine forall_congr' fun j ↦ ?_
  rw [← abs_mul_rpow_pow_sub_two hk, pow_lt_one_iff_of_nonneg
    (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)) (by omega : k - 2 ≠ 0)]

/- Third item of Property 3.2 (`main.tex:679`, subscript typo `\lambda_i` -> `\lambda_j` fixed). -/
/-- Unconditional fractional-power divergence characterization (`3 ≤ k`):
`‖discDynIter (odecoTensor lam u) x₀ t‖ → ∞` iff
`1 < |∑ v, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2))` for some mode `j`. -/
theorem tendsto_norm_atTop_discDynIter_odecoTensor_iff_abs_rpow (hk : 3 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) :
    Tendsto (fun t : ℕ ↦ ‖discDynIter (odecoTensor (k := k) lam u) x₀ t‖) atTop atTop ↔
      ∃ j : V, 1 < |∑ v : V, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2)) := by
  rw [tendsto_norm_atTop_discDynIter_odecoTensor_iff hk hu lam x₀]
  refine exists_congr fun j ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rintro h0; rw [h0, abs_zero, zero_rpow_one_div_sub_two hk, mul_zero] at h; linarith

/-- Polynomial-power divergence characterization (`3 ≤ k`):
`‖discDynIter (odecoTensor lam u) x₀ t‖ → ∞` iff
`1 < |lam j * (∑ v, u j v * x₀ v) ^ (k - 2)|` for some mode `j`. -/
theorem tendsto_norm_atTop_discDynIter_odecoTensor_iff_pow (hk : 3 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) :
    Tendsto (fun t : ℕ ↦ ‖discDynIter (odecoTensor (k := k) lam u) x₀ t‖) atTop atTop ↔
      ∃ j : V, 1 < |lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2)| := by
  rw [tendsto_norm_atTop_discDynIter_odecoTensor_iff_abs_rpow hk hu lam x₀]
  refine exists_congr fun j ↦ ?_
  rw [← abs_mul_rpow_pow_sub_two hk, one_lt_pow_iff_of_nonneg
    (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)) (by omega : k - 2 ≠ 0)]

/-- Unconditional local open-ball super-attraction of the origin for `3 ≤ k`: for every orthogonal
decomposition `(lam, u)` of order `k ≥ 3`, there is an open ball `‖x₀‖ < δ` around `0` on which
every discrete-time trajectory converges to `0`, regardless of the signs or magnitudes of `lam`. -/
theorem exists_ball_tendsto_zero_discDynIter_odecoTensor (hk : 3 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) :
    ∃ δ > 0, ∀ x₀ : V → ℝ, ‖x₀‖ < δ →
      Tendsto (discDynIter (odecoTensor (k := k) lam u) x₀) atTop (𝓝 0) := by
  let c : V → ℝ := fun j ↦ (∑ v : V, |u j v|) * |lam j| ^ (1 / ((k : ℝ) - 2))
  have hc_nonneg (j : V) : 0 ≤ c j :=
    mul_nonneg (Finset.sum_nonneg fun v _ ↦ abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  let C : ℝ := 1 + ∑ j : V, c j
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ j : V, c j := Finset.sum_nonneg fun j _ ↦ hc_nonneg j
    dsimp [C]; linarith
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, fun x₀ hx₀ ↦ ?_⟩
  rw [tendsto_zero_discDynIter_odecoTensor_iff_abs_rpow hk hu lam x₀]; intro j
  have hcj_le : c j ≤ C := by
    have hj := Finset.single_le_sum (fun i _ ↦ hc_nonneg i) (Finset.mem_univ j)
    dsimp [C]; linarith
  calc |∑ v : V, u j v * x₀ v| * |lam j| ^ (1 / ((k : ℝ) - 2))
      ≤ ((∑ v : V, |u j v|) * ‖x₀‖) * |lam j| ^ (1 / ((k : ℝ) - 2)) :=
        mul_le_mul_of_nonneg_right (abs_modal_le_sum_abs_mul_norm (u j) x₀)
          (Real.rpow_nonneg (abs_nonneg _) _)
    _ = c j * ‖x₀‖ := by dsimp [c]; ring
    _ ≤ C * ‖x₀‖ := mul_le_mul_of_nonneg_right hcj_le (norm_nonneg x₀)
    _ < C * C⁻¹ := mul_lt_mul_of_pos_left hx₀ hC_pos
    _ = 1 := mul_inv_cancel₀ hC_pos.ne'
end NonlinearStability

/-! ### Section 4: Linear (`k = 2`) Graph/Matrix Discrete-Time Stability (`main.tex:685`) -/

section LinearStability
variable {V : Type*} [Fintype V]

/-- Linear (`k = 2`) discrete-time trajectory boundedness characterization:
`discDynIter (odecoTensor lam u) x₀` is bounded iff every mode `j` satisfies
`∑ v, u j v * x₀ v = 0 ∨ |lam j| ≤ 1`. -/
theorem isBounded_discDynIter_odecoTensor_two_iff {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) :
    Bornology.IsBounded (Set.range (discDynIter (odecoTensor (k := 2) lam u) x₀)) ↔
      ∀ j : V, ∑ v : V, u j v * x₀ v = 0 ∨ |lam j| ≤ 1 := by
  refine ⟨fun hbdd j ↦ ?_, fun hall ↦ ?_⟩
  · by_cases hα : ∑ v : V, u j v * x₀ v = 0
    · exact Or.inl hα
    · right; by_contra hgt; push Not at hgt
      obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
      have hlim : Tendsto (fun t : ℕ ↦ |lam j| ^ t * |∑ v : V, u j v * x₀ v|) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const (abs_pos.mpr hα)
      obtain ⟨t, ht⟩ :=
        (Filter.tendsto_atTop.mp hlim ((max R 0 + 1) * ∑ v : V, |u j v|)).exists
      have hmem := mem_closedBall_zero_iff.mp (hR ⟨t, rfl⟩)
      have hmod := abs_modal_le_sum_abs_mul_norm (u j)
        (discDynIter (odecoTensor (k := 2) lam u) x₀ t)
      rw [modal_discDynIter_odecoTensor_two hu, abs_mul, abs_pow] at hmod
      have hle_R : (∑ v : V, |u j v|) * ‖discDynIter (odecoTensor (k := 2) lam u) x₀ t‖ ≤
          (∑ v : V, |u j v|) * max R 0 :=
        mul_le_mul_of_nonneg_left (hmem.trans (le_max_left R 0)) (hu.sum_abs_pos j).le
      nlinarith [hu.sum_abs_pos j]
  · refine (Metric.isBounded_iff_subset_closedBall 0).mpr ?_
    let M : ℝ := Real.sqrt (∑ j : V, (∑ v : V, u j v * x₀ v) ^ 2)
    refine ⟨M, ?_⟩; rintro _ ⟨t, rfl⟩; rw [mem_closedBall_zero_iff]
    have hsq : ‖discDynIter (odecoTensor (k := 2) lam u) x₀ t‖ ^ 2 ≤ M ^ 2 := by
      calc ‖discDynIter (odecoTensor (k := 2) lam u) x₀ t‖ ^ 2
          ≤ ∑ v : V, (discDynIter (odecoTensor (k := 2) lam u) x₀ t v) ^ 2 := norm_pi_sq_le_sum_sq _
        _ = ∑ j : V, (∑ v : V, u j v * discDynIter (odecoTensor (k := 2) lam u) x₀ t v) ^ 2 :=
              hu.parseval _
        _ ≤ ∑ j : V, (∑ v : V, u j v * x₀ v) ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [modal_discDynIter_odecoTensor_two hu, mul_pow]
              rcases hall j with h0 | hle
              · simp [h0]
              · have hpow : (lam j ^ t) ^ 2 ≤ 1 := by
                  rw [← sq_abs, abs_pow]
                  exact pow_le_one₀ (pow_nonneg (abs_nonneg _) _)
                    (pow_le_one₀ (abs_nonneg _) hle)
                exact mul_le_of_le_one_left (sq_nonneg _) hpow
        _ = M ^ 2 := (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (Real.sqrt_nonneg _)))

/-- Linear (`k = 2`) discrete-time convergence characterization:
`discDynIter (odecoTensor lam u) x₀` converges to `0` iff every mode `j` satisfies
`∑ v, u j v * x₀ v = 0 ∨ |lam j| < 1`. -/
theorem tendsto_zero_discDynIter_odecoTensor_two_iff {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) :
    Tendsto (discDynIter (odecoTensor (k := 2) lam u) x₀) atTop (𝓝 0) ↔
      ∀ j : V, ∑ v : V, u j v * x₀ v = 0 ∨ |lam j| < 1 := by
  refine ⟨fun hlim j ↦ ?_, fun hall ↦ tendsto_pi_nhds.mpr fun v ↦ ?_⟩
  · by_cases hα : ∑ v : V, u j v * x₀ v = 0
    · exact Or.inl hα
    · right
      have hmod_lim : Tendsto (fun t : ℕ ↦
          |∑ v : V, u j v * discDynIter (odecoTensor (k := 2) lam u) x₀ t v|) atTop (𝓝 0) := by
        have hc : Continuous (fun y : V → ℝ ↦ |∑ v : V, u j v * y v|) := by fun_prop
        simpa only [Function.comp_def, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
          abs_zero] using (hc.tendsto 0).comp hlim
      by_contra hge; push Not at hge
      have hlow (t : ℕ) : |∑ v : V, u j v * x₀ v| ≤
          |∑ v : V, u j v * discDynIter (odecoTensor (k := 2) lam u) x₀ t v| := by
        rw [modal_discDynIter_odecoTensor_two hu, abs_mul, abs_pow]
        exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hge)
      obtain ⟨t, hlt⟩ := (Metric.tendsto_nhds.mp hmod_lim _ (abs_pos.mpr hα)).exists
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hlt; linarith [hlow t]
  · have hmod_zero (j : V) : Tendsto (fun t : ℕ ↦
        ∑ w : V, u j w * discDynIter (odecoTensor (k := 2) lam u) x₀ t w) atTop (𝓝 0) := by
      simp_rw [modal_discDynIter_odecoTensor_two hu]
      rcases hall j with h0 | hlt
      · simp [h0]
      · simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).mul_const
          (∑ w : V, u j w * x₀ w)
    have hexp (t : ℕ) : discDynIter (odecoTensor (k := 2) lam u) x₀ t v =
        ∑ j : V, (∑ w : V, u j w * discDynIter (odecoTensor (k := 2) lam u) x₀ t w) * u j v := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun (hu.expand (discDynIter (odecoTensor (k := 2) lam u) x₀ t)) v
    simp_rw [hexp]
    have hpi : Tendsto (fun t : ℕ ↦ fun j : V ↦
        ∑ w : V, u j w * discDynIter (odecoTensor (k := 2) lam u) x₀ t w) atTop (𝓝 0) :=
      tendsto_pi_nhds.mpr hmod_zero
    have hlin : Continuous (fun y : V → ℝ ↦ ∑ j : V, y j * u j v) := by fun_prop
    simpa only [Function.comp_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero] using
      (hlin.tendsto 0).comp hpi

/-- Linear (`k = 2`) discrete-time norm divergence characterization:
`‖discDynIter (odecoTensor lam u) x₀ t‖ → ∞` iff some active mode `j`
(`∑ v, u j v * x₀ v ≠ 0`) satisfies `1 < |lam j|`. -/
theorem tendsto_norm_atTop_discDynIter_odecoTensor_two_iff {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x₀ : V → ℝ) :
    Tendsto (fun t : ℕ ↦ ‖discDynIter (odecoTensor (k := 2) lam u) x₀ t‖) atTop atTop ↔
      ∃ j : V, ∑ v : V, u j v * x₀ v ≠ 0 ∧ 1 < |lam j| := by
  refine ⟨fun hlim ↦ ?_, ?_⟩
  · by_contra hno; push Not at hno
    have hbdd := (isBounded_discDynIter_odecoTensor_two_iff hu lam x₀).mpr fun j ↦ by
      by_cases h0 : ∑ v : V, u j v * x₀ v = 0
      · exact Or.inl h0
      · exact Or.inr (hno j h0)
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hbdd
    obtain ⟨t, ht⟩ := (Filter.tendsto_atTop.mp hlim (R + 1)).exists
    have hmem := mem_closedBall_zero_iff.mp (hR ⟨t, rfl⟩); linarith
  · rintro ⟨j, hα, hgt⟩
    have hlim_mod : Tendsto (fun t : ℕ ↦ |lam j| ^ t * |∑ v : V, u j v * x₀ v|) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const (abs_pos.mpr hα)
    refine Filter.tendsto_atTop.mpr fun R ↦ ?_
    filter_upwards [Filter.tendsto_atTop.mp hlim_mod (max R 0 * ∑ v : V, |u j v|)] with t ht
    have hmod := abs_modal_le_sum_abs_mul_norm (u j)
      (discDynIter (odecoTensor (k := 2) lam u) x₀ t)
    rw [modal_discDynIter_odecoTensor_two hu, abs_mul, abs_pow] at hmod
    have hle1 : (∑ v : V, |u j v|) * max R 0 ≤
        (∑ v : V, |u j v|) * ‖discDynIter (odecoTensor (k := 2) lam u) x₀ t‖ :=
      (mul_comm _ _).trans_le (ht.trans hmod)
    exact (le_max_left R 0).trans (le_of_mul_le_mul_left hle1 (hu.sum_abs_pos j))
end LinearStability

/-! ### Section 5: Fixed-Point Classification, Nonlinear (`3 ≤ k`) Instability, and Linear (`k = 2`)
Shift Invariance (`main.tex:681, 685`) -/

section FixedPoints
variable {k : ℕ} {V : Type*} [Fintype V]

/-- Discrete-time fixed-point classification (`1 ≤ k`): `discDynStep (odecoTensor lam u) x_e = x_e`
holds iff every mode `j` satisfies
`lam j * (∑ v, u j v * x_e v) ^ (k - 1) = ∑ v, u j v * x_e v`. -/
theorem discDynStep_odecoTensor_eq_self_iff (hk : 1 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) (x_e : V → ℝ) :
    discDynStep (odecoTensor (k := k) lam u) x_e = x_e ↔
      ∀ j : V, lam j * (∑ v : V, u j v * x_e v) ^ (k - 1) = ∑ v : V, u j v * x_e v := by
  rw [hu.ext_iff]; exact forall_congr' fun j ↦ by rw [modal_discDynStep_odecoTensor hk hu]

/- General refutation of `main.tex:681` (Erratum 3c) for all nonlinear orders `3 ≤ k`. -/
/-- Every nonzero discrete-time fixed point of an order-`k` (`3 ≤ k`) orthogonally decomposable
tensor is unstable: for any `x_e ≠ 0` satisfying `discDynStep (odecoTensor lam u) x_e = x_e` and
every radius `δ > 0`, there exists `x₀` with `‖x₀ - x_e‖ < δ` whose trajectory diverges in norm. -/
theorem unstable_of_ne_zero_fixedPoint_discDynStep_odecoTensor (hk : 3 ≤ k) {u : V → V → ℝ}
    (hu : IsOrthonormalVecBasis u) (lam : V → ℝ) {x_e : V → ℝ}
    (hfix : discDynStep (odecoTensor (k := k) lam u) x_e = x_e) (hne : x_e ≠ 0) :
    ∀ δ > (0 : ℝ), ∃ x₀ : V → ℝ, ‖x₀ - x_e‖ < δ ∧
      Tendsto (fun t ↦ ‖discDynIter (odecoTensor (k := k) lam u) x₀ t‖) atTop atTop := by
  intro δ hδ
  have hex : ∃ j : V, ∑ v : V, u j v * x_e v ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (hu.eq_zero_iff.mpr hall)
  obtain ⟨j, hα⟩ := hex
  set α : ℝ := ∑ v : V, u j v * x_e v
  have hmode : lam j * α ^ (k - 1) = α :=
    (discDynStep_odecoTensor_eq_self_iff (by omega) hu lam x_e).mp hfix j
  have hprod : lam j * α ^ (k - 2) = 1 := by
    apply mul_right_cancel₀ hα
    calc lam j * α ^ (k - 2) * α = lam j * (α ^ (k - 2) * α) := by ring
      _ = lam j * α ^ (k - 1) := by rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
      _ = 1 * α := by rw [hmode, one_mul]
  have huj_pos : 0 < ‖u j‖ := norm_pos_iff.mpr (hu.vec_ne_zero j)
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  let ε : ℝ := δ / (2 * (|α| * ‖u j‖))
  have hε_pos : 0 < ε := by positivity
  let x₀ : V → ℝ := x_e + (ε * α) • u j
  refine ⟨x₀, ?_, ?_⟩
  · have hsub : x₀ - x_e = (ε * α) • u j := add_sub_cancel_left x_e _
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε_pos]
    have hcalc : ε * |α| * ‖u j‖ = δ / 2 := by dsimp [ε]; field_simp [hα_pos.ne', huj_pos.ne']
    linarith
  · rw [tendsto_norm_atTop_discDynIter_odecoTensor_iff_pow hk hu lam x₀]
    refine ⟨j, ?_⟩
    have hmodal : (∑ v : V, u j v * x₀ v) = (1 + ε) * α := by
      calc (∑ v : V, u j v * x₀ v)
          = (∑ v : V, u j v * x_e v) + (ε * α) * ∑ v : V, u j v * u j v := by
              simp only [x₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
                Finset.sum_add_distrib, Finset.mul_sum]
              exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
        _ = α + (ε * α) * 1 := by rw [hu.sum_mul_self j]
        _ = (1 + ε) * α := by ring
    have hval : lam j * (∑ v : V, u j v * x₀ v) ^ (k - 2) = (1 + ε) ^ (k - 2) := by
      rw [hmodal, mul_pow]
      calc lam j * ((1 + ε) ^ (k - 2) * α ^ (k - 2))
          = (lam j * α ^ (k - 2)) * (1 + ε) ^ (k - 2) := by ring
        _ = (1 + ε) ^ (k - 2) := by rw [hprod, one_mul]
    rw [hval, abs_of_pos (by positivity)]
    exact one_lt_pow₀ (by linarith) (by omega)

/- Concrete 1D cubic (`k = 4`) counterexample for `main.tex:681` (Erratum 3c). -/
/-- For the one-dimensional cubic map `x(t + 1) = x(t)^3` (`k = 4` on `Fin 1`), the origin `0`
attracts the open unit ball `‖x₀‖ < 1`, whereas the nonzero fixed point `x_e = fun _ ↦ 1` is
unstable: every `δ`-neighborhood of `x_e` contains initial states whose trajectories diverge in
norm. -/
theorem erratum3c_disc_nonzero_fixedPoint_counterexample :
    let lam : Fin 1 → ℝ := fun _ ↦ 1
    let u : Fin 1 → Fin 1 → ℝ := stdVecBasis (Fin 1)
    let T : Hypermatrix 4 (Fin 1) ℝ := odecoTensor lam u
    let x_e : Fin 1 → ℝ := fun _ ↦ 1
    discDynStep T x_e = x_e ∧
      (∀ x₀ : Fin 1 → ℝ, ‖x₀‖ < 1 → Tendsto (discDynIter T x₀) atTop (𝓝 0)) ∧
      ∀ δ > (0 : ℝ), ∃ x₀ : Fin 1 → ℝ, ‖x₀ - x_e‖ < δ ∧
        Tendsto (fun t ↦ ‖discDynIter T x₀ t‖) atTop atTop := by
  intro lam u T x_e
  have hu : IsOrthonormalVecBasis u := isOrthonormalVecBasis_stdVecBasis
  have hfix : discDynStep T x_e = x_e :=
    (discDynStep_odecoTensor_eq_self_iff (by decide) hu lam x_e).mpr fun j ↦ by simp [lam, u, x_e]
  have hne : x_e ≠ 0 := fun h0 ↦ by have h1 := congrFun h0 0; simp [x_e] at h1
  refine ⟨hfix, fun x₀ hx₀ ↦ ?_,
    unstable_of_ne_zero_fixedPoint_discDynStep_odecoTensor (by decide) hu lam hfix hne⟩
  rw [tendsto_zero_discDynIter_odecoTensor_iff (by decide) hu lam x₀]; intro j; right
  have hj0 : j = 0 := Subsingleton.elim j 0
  have hnorm : |x₀ 0| < 1 :=
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x₀ 0 : |x₀ 0| ≤ ‖x₀‖).trans_lt hx₀
  simpa [hj0, lam, u] using hnorm

private lemma discDynStep_two_sub (T : Hypermatrix 2 V ℝ) (x y : V → ℝ) :
    discDynStep T (x - y) = discDynStep T x - discDynStep T y := by
  funext i; simp only [discDynStep_apply, contract_apply_succ, Fin.prod_univ_one, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linear (`k = 2`) equilibrium shift invariance: if `x_e` is a fixed point of
`discDynStep (odecoTensor (k := 2) lam u)`, then shifting the initial condition by `-x_e` shifts
the entire discrete-time trajectory by `-x_e`, so `x_e` inherits the exact stability, convergence,
and divergence behavior of `0`. -/
theorem discDynIter_odecoTensor_two_sub_eq (lam : V → ℝ) (u : V → V → ℝ) {x_e : V → ℝ}
    (hfix : discDynStep (odecoTensor (k := 2) lam u) x_e = x_e) (x₀ : V → ℝ) (t : ℕ) :
    discDynIter (odecoTensor (k := 2) lam u) (x₀ - x_e) t =
      discDynIter (odecoTensor (k := 2) lam u) x₀ t - x_e := by
  induction t with
  | zero => rfl
  | succ n ih => rw [discDynIter_succ, ih, discDynStep_two_sub, hfix, ← discDynIter_succ]
end FixedPoints

end Papers.arxiv_2305_03875
