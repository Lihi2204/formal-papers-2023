module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Sun, Li Shen, Shixiang Chen, Jingwei
   Sun, Jing Li, Guangzhong Sun, Dacheng Tao, "FedLALR: Client-Specific Adaptive Learning Rates
   Achieve Linear Speedup for Non-IID Data", arXiv:2309.09719 (v1),
   https://arxiv.org/abs/2309.09719. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09719.VariationBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# FedLALR Extrapolated Iterate Increments and Client-Drift Bounds

Formalizes the extrapolated iterate decomposition (Lemma 1) and deterministic pointwise and
cumulative client-drift bounds (Lemmas 26, 27, 29, and Appendix 3 Lemmas 37–38) of Hao Sun,
Li Shen, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, and Dacheng Tao, *"FedLALR:
Client-Specific Adaptive Learning Rates Achieve Linear Speedup for Non-IID Data"*
(`arXiv:2309.09719v1`), under standard Lean axioms.

## Main declarations

- **Extrapolated iterate decompositions (Lemma 1)**:
  `flatXBar_add_one_sub`, `flatZ_add_one_sub`, `flatMomentumDiff_eq_sum_syncAverage`,
  `flatZ_add_one_sub_syncAverage`.
- **Extrapolation lag & intra-round drift (Lemma 26, Appendix 3 Lemma 37)**:
  `norm_sq_flatZ_sub_flatXBar_le`, `localX_eq_roundState_x_sub_sum`,
  `norm_sq_barLocalX_sub_roundState_x_le`, `norm_sq_localX_sub_roundState_x_le`.
- **Client-drift bounds (Lemmas 27, 29, Appendix 3 Lemma 38)**:
  `avg_norm_sq_flatXBar_sub_flatX_le_sharp`, `avg_norm_sq_flatXBar_sub_flatX_le`,
  `avg_norm_sq_flatXBar_sub_flatX_le_of_mono`,
  `avg_norm_sq_flatXBar_sub_flatX_restartZero_le_sharp`,
  `avg_norm_sq_flatXBar_sub_flatX_restartZero_le`.

## Source correspondence

- `6-Appendix.tex:157-186`: Lemma 1 (`flatZ_add_one_sub_syncAverage`).
- `6-Appendix.tex:1188-1286`: Lemmas 26–27.
- `6-Appendix-2.tex:44-51`: Lemma 29 (`mom = .restartZero`).
- `6-Appendix-3.tex:314-411`:
  Adaptive-interval extrapolation lag and client-drift bounds.

## Formalization notes

- Lemma 1 (`6-Appendix.tex:165`) prints `M_{t-1,i}` in the third term as a
  typographical subscript for `M_{r-1,i}` (used throughout its proof at lines 177–181), and holds
  for `mom = .syncAverage` where synchronized momenta sum to the prior client sum.
-/

@[expose] public section

namespace Papers.arxiv_2309_09719

section IterateIncrementsAndDrift
variable {d N : ℕ} {mom : MomentumStrategy} {sync : SecondMomentSync}
  {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
  {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} {G_inf : ℝ}
  (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
  (hε : 0 < ε) (hG : 0 ≤ G_inf) (hg : IsBoundedTrajectoryGrad g G_inf)

section
include hN hK

/-- One-step increment of the client-averaged iterate `flatXBar`. -/
theorem flatXBar_add_one_sub (r : ℕ) :
    flatXBar mom sync x0 α β₁ β₂ ε K g (r + 1) - flatXBar mom sync x0 α β₁ β₂ ε K g r =
      - α • ((1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatM mom sync x0 α β₁ β₂ ε K g r i)
          (flatTheta mom sync x0 α β₁ β₂ ε K g r i)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  cases r with
  | zero => rw [flatXBar_one hN (hK 0), flatXBar_zero hN, sub_self]; ext j; simp [hadamard_def]
  | succ r' =>
    set r := r' + 1; set t := adapRound K r; set k := adapLocalStep K r
    have hdec : cumSteps K t + k = r := cumSteps_adapRound_add_adapLocalStep (Nat.succ_pos r')
    have hk1 : 1 ≤ k := adapLocalStep_pos K r; have hk2 : k ≤ K t := adapLocalStep_le hK r
    rcases lt_or_eq_of_le hk2 with hlt | heq
    · ext j; rw [PiLp.sub_apply, flatXBar_def, flatXBar_def,
        show r + 1 = cumSteps K t + (k + 1) by omega, ← hdec]
      simp only [PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, flatX_cumSteps_add hK t hk1 hk2,
        flatX_cumSteps_add hK t (by omega) hlt, localX_succ_of_pos t hk1,
        flatM_cumSteps_add hK t hk1 hk2, flatTheta_cumSteps_add hK t hk1 hk2,
        PiLp.sub_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
    · have hsx : ∀ i : Fin N, flatX mom sync x0 α β₁ β₂ ε K g (r + 1) i =
          (1 / (N : ℝ)) • ∑ i' : Fin N, (localX mom sync x0 α β₁ β₂ ε K g t (K t) i' -
            α • hadamard (localM mom sync x0 α β₁ β₂ ε K g t (K t) i')
              (localEta mom sync x0 α β₁ β₂ ε K g t (K t) i')) := fun i ↦ by
        rw [show r + 1 = cumSteps K (t + 1) + 1 by rw [cumSteps_succ]; omega,
          flatX_cumSteps_add hK (t + 1) le_rfl (hK (t + 1)) i, localX_one,
          roundState_succ, serverUpdate_x]
        congr 1; refine Finset.sum_congr rfl fun i' _ ↦ by
          simpa only [localX_def, Nat.add_sub_cancel, localTrace_def] using
            localX_succ_of_pos (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
              (β₂ := β₂) (ε := ε) (K := K) (g := g) t (hK t) i'
      ext j; rw [PiLp.sub_apply, flatXBar_def, flatXBar_def]; simp_rw [hsx]; rw [← hdec, heq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, PiLp.smul_apply,
        nsmul_eq_mul, smul_eq_mul, euclid_sum_apply, flatX_cumSteps_add hK t (hK t) le_rfl,
        flatM_cumSteps_add hK t (hK t) le_rfl, flatTheta_cumSteps_add hK t (hK t) le_rfl,
        PiLp.sub_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]; field_simp [hNpos.ne']; ring

/-- One-step decomposition of the momentum-extrapolated iterate `flatZ (r + 1) - flatZ r`. -/
theorem flatZ_add_one_sub (hβ₁ : β₁ ≠ 1) {r : ℕ} (hr : 1 ≤ r) :
    flatZ mom sync x0 α β₁ β₂ ε K g (r + 1) - flatZ mom sync x0 α β₁ β₂ ε K g r =
      - α • ((1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatG K g r i) (flatTheta mom sync x0 α β₁ β₂ ε K g r i)) +
      flatMomentumDiff mom sync x0 α β₁ β₂ ε K g r := by
  have h1β : 1 - β₁ ≠ 0 := sub_ne_zero.mpr hβ₁.symm
  have hZ : flatZ mom sync x0 α β₁ β₂ ε K g (r + 1) - flatZ mom sync x0 α β₁ β₂ ε K g r =
      (1 / (1 - β₁)) • (flatXBar mom sync x0 α β₁ β₂ ε K g (r + 1) -
        flatXBar mom sync x0 α β₁ β₂ ε K g r) - (β₁ / (1 - β₁)) •
      (flatXBar mom sync x0 α β₁ β₂ ε K g r - flatXBar mom sync x0 α β₁ β₂ ε K g (r - 1)) := by
    ext j; simp only [flatZ_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      Nat.add_sub_cancel]; field_simp [h1β]; ring
  have hsp := flatXBar_add_one_sub (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (β₂ := β₂) (ε := ε) (g := g) hN hK (r - 1)
  rw [Nat.sub_add_cancel hr] at hsp
  have hm : ∀ i : Fin N, flatM mom sync x0 α β₁ β₂ ε K g r i =
      β₁ • localM mom sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r - 1) i +
        (1 - β₁) • flatG K g r i := fun i ↦ by
    have hr0 : r ≠ 0 := by omega
    have hk' : adapLocalStep K r = (adapLocalStep K r - 1) + 1 :=
      (Nat.sub_add_cancel (adapLocalStep_pos K r)).symm
    rw [flatM_def, flatG_def, ite_eq_right_iff.mpr (fun h ↦ (hr0 h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hr0 h).elim)]
    conv_lhs => rw [hk']; rw [localM_succ, ← hk']
  rw [hZ, flatXBar_add_one_sub hN hK r, hsp, flatMomentumDiff_def]
  ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    euclid_sum_apply, hadamard_apply, hm, Finset.sum_sub_distrib]
  simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; field_simp [h1β]; ring

/-- Splitting of `flatMomentumDiff .syncAverage ... r` into step-size and sync-mismatch sums. -/
theorem flatMomentumDiff_eq_sum_syncAverage {r : ℕ} (hr : 1 ≤ r) :
    flatMomentumDiff .syncAverage sync x0 α β₁ β₂ ε K g r =
      (α * β₁ / (1 - β₁)) • ((1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatM .syncAverage sync x0 α β₁ β₂ ε K g (r - 1) i)
          (flatTheta .syncAverage sync x0 α β₁ β₂ ε K g (r - 1) i -
            flatTheta .syncAverage sync x0 α β₁ β₂ ε K g r i)) -
      (α * β₁ / (1 - β₁)) • ((1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard
          (localM .syncAverage sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r - 1) i -
            flatM .syncAverage sync x0 α β₁ β₂ ε K g (r - 1) i)
          (flatTheta .syncAverage sync x0 α β₁ β₂ ε K g r i -
            localEta .syncAverage sync x0 α β₁ β₂ ε K g (adapRound K r)
              (adapLocalStep K r - 1) i)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set t := adapRound K r; set k := adapLocalStep K r
  have hdec : cumSteps K t + k = r := cumSteps_adapRound_add_adapLocalStep hr
  have hk1 : 1 ≤ k := adapLocalStep_pos K r; have hk2 : k ≤ K t := adapLocalStep_le hK r
  rw [flatMomentumDiff_def]; ext j
  let a := fun i ↦ flatM .syncAverage sync x0 α β₁ β₂ ε K g (r - 1) i j
  let a' := fun i ↦ localM .syncAverage sync x0 α β₁ β₂ ε K g t (k - 1) i j
  let b := fun i ↦ flatTheta .syncAverage sync x0 α β₁ β₂ ε K g (r - 1) i j
  let c := fun i ↦ flatTheta .syncAverage sync x0 α β₁ β₂ ε K g r i j
  let e := fun i ↦ localEta .syncAverage sync x0 α β₁ β₂ ε K g t (k - 1) i j
  have hcan : ∑ i : Fin N, (a i - a' i) * e i = 0 := by
    rcases eq_or_lt_of_le hk1 with hke | hkg
    · have he_eq : ∀ i, e i =
          1 / Real.sqrt ((roundState .syncAverage sync x0 α β₁ β₂ ε K g t).vHat j) :=
        fun _ ↦ by simp only [e, ← hke, Nat.sub_self, localEta_apply, localVHat_zero]
      simp_rw [he_eq, ← Finset.sum_mul]
      have hms : ∑ i : Fin N, (a i - a' i) = 0 := by
        simp only [a, a', show r - 1 = cumSteps K t by omega, ← hke, Nat.sub_self]; cases t with
        | zero =>
          simp [cumSteps_zero, localM_zero, roundState_zero, initServerState_m, initLocalState_m]
        | succ t' =>
          simp_rw [localM_zero, initLocalState_m, roundState_succ, serverUpdate_m, PiLp.smul_apply,
            smul_eq_mul, euclid_sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            show ∀ i, flatM .syncAverage sync x0 α β₁ β₂ ε K g (cumSteps K (t' + 1)) i j =
              (localRollout .syncAverage α β₁ β₂
                (roundState .syncAverage sync x0 α β₁ β₂ ε K g t') (fun κ ↦ g t' κ i) (K t')).m j
              from fun i ↦ by
                rw [cumSteps_succ, flatM_cumSteps_add hK t' (hK t') le_rfl i,
                  localM_def, localTrace_def]]
          field_simp [hNpos.ne']; ring
      rw [hms, zero_mul]
    · exact Finset.sum_eq_zero fun i _ ↦ by
        dsimp only [a, a']; rw [show r - 1 = cumSteps K t + (k - 1) by omega,
          flatM_cumSteps_add hK t (by omega) (by omega) i, sub_self, zero_mul]
  have hs : ∑ i : Fin N, (a i * b i - a' i * c i) =
      (∑ i : Fin N, a i * (b i - c i)) - ∑ i : Fin N, (a' i - a i) * (c i - e i) := by
    have hd : ∑ i : Fin N, (a i * b i - a' i * c i) -
        ((∑ i : Fin N, a i * (b i - c i)) - ∑ i : Fin N, (a' i - a i) * (c i - e i)) =
        ∑ i : Fin N, (a i - a' i) * e i := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, hadamard_apply]
  dsimp only [a, a', b, c, e, t, k] at hs; rw [← mul_sub, ← mul_sub, hs]

/-- Expanded one-step decomposition of `flatZ .syncAverage ... (r + 1) - flatZ ... r`. -/
theorem flatZ_add_one_sub_syncAverage (hβ₁ : β₁ ≠ 1) {r : ℕ} (hr : 1 ≤ r) :
    flatZ .syncAverage sync x0 α β₁ β₂ ε K g (r + 1) -
      flatZ .syncAverage sync x0 α β₁ β₂ ε K g r =
      (α * β₁ / (1 - β₁)) • ((1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatM .syncAverage sync x0 α β₁ β₂ ε K g (r - 1) i)
          (flatTheta .syncAverage sync x0 α β₁ β₂ ε K g (r - 1) i -
            flatTheta .syncAverage sync x0 α β₁ β₂ ε K g r i)) -
      α • ((1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (flatG K g r i) (flatTheta .syncAverage sync x0 α β₁ β₂ ε K g r i)) -
      (α * β₁ / (1 - β₁)) • ((1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard
          (localM .syncAverage sync x0 α β₁ β₂ ε K g (adapRound K r) (adapLocalStep K r - 1) i -
            flatM .syncAverage sync x0 α β₁ β₂ ε K g (r - 1) i)
          (flatTheta .syncAverage sync x0 α β₁ β₂ ε K g r i -
            localEta .syncAverage sync x0 α β₁ β₂ ε K g (adapRound K r)
              (adapLocalStep K r - 1) i)) := by
  rw [flatZ_add_one_sub hN hK hβ₁ hr, flatMomentumDiff_eq_sum_syncAverage hN hK hr]
  ext j; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    euclid_sum_apply, hadamard_apply]; ring

include hβ₁0 hβ₁1 hε hG hg

/-- Pointwise squared-norm bound on `flatZ r - flatXBar r`. -/
theorem norm_sq_flatZ_sub_flatXBar_le (r : ℕ) :
    ‖flatZ mom sync x0 α β₁ β₂ ε K g r - flatXBar mom sync x0 α β₁ β₂ ε K g r‖ ^ 2 ≤
      (α * β₁ / (1 - β₁)) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [show flatZ mom sync x0 α β₁ β₂ ε K g r - flatXBar mom sync x0 α β₁ β₂ ε K g r =
    (β₁ / (1 - β₁)) • (flatXBar mom sync x0 α β₁ β₂ ε K g r -
      flatXBar mom sync x0 α β₁ β₂ ε K g (r - 1)) by rw [flatZ_def, add_sub_cancel_left],
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  cases r with
  | zero =>
    simp only [Nat.zero_sub, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
  | succ r =>
    rw [Nat.add_sub_cancel, flatXBar_add_one_sub hN hK r, norm_smul, mul_pow, Real.norm_eq_abs,
      abs_neg, sq_abs]
    have havg : ‖(1 / (N : ℝ)) • ∑ i : Fin N, hadamard (flatM mom sync x0 α β₁ β₂ ε K g r i)
        (flatTheta mom sync x0 α β₁ β₂ ε K g r i)‖ ^ 2 ≤ (d : ℝ) * G_inf ^ 2 / ε ^ 2 :=
      (norm_avg_sq_le _).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
        (g := fun _ ↦ (d : ℝ) * G_inf ^ 2 / ε ^ 2) fun i _ ↦
        (norm_hadamard_sq_le_of_abs_le (x := flatM mom sync x0 α β₁ β₂ ε K g r i)
          (y := flatTheta mom sync x0 α β₁ β₂ ε K g r i) (B := 1 / ε) (by positivity) fun j ↦ by
          have h := flatTheta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
            (β₁ := β₁) (β₂ := β₂) (K := K) (g := g) hN hε r i j
          rw [abs_of_nonneg h.1]; exact h.2).trans ((mul_le_mul_of_nonneg_left
            (norm_sq_flatM_le hN hβ₁0 hβ₁1 hG hg r i) (sq_nonneg _)).trans_eq (by ring)))
        (by positivity)).trans_eq (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hNpos.ne']))
    have hm := mul_le_mul_of_nonneg_left havg
      (mul_nonneg (sq_nonneg (β₁ / (1 - β₁))) (sq_nonneg α))
    calc _ = (β₁ / (1 - β₁)) ^ 2 * α ^ 2 * _ := by ring
      _ ≤ (β₁ / (1 - β₁)) ^ 2 * α ^ 2 * ((d : ℝ) * G_inf ^ 2 / ε ^ 2) := hm
      _ = _ := by ring
end

/-- Expansion of `localX t k i` from the round-start server parameter `(roundState ... t).x`. -/
theorem localX_eq_roundState_x_sub_sum (t : ℕ) {k : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    localX mom sync x0 α β₁ β₂ ε K g t k i = (roundState mom sync x0 α β₁ β₂ ε K g t).x -
      ∑ κ ∈ Finset.Icc 1 (k - 1), α • hadamard (localM mom sync x0 α β₁ β₂ ε K g t κ i)
        (localEta mom sync x0 α β₁ β₂ ε K g t κ i) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [localX_succ_of_pos t hm i, ih, Nat.add_sub_cancel,
      show Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) by ext κ; simp [Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp [Finset.mem_Icc]; omega)]; abel

section
include hβ₁0 hβ₁1 hG hg

private theorem abs_localM_sub_pow_m0_le (t κ : ℕ) (i : Fin N) (j : Fin d) :
    |localM mom sync x0 α β₁ β₂ ε K g t κ i j -
        β₁ ^ κ * localM mom sync x0 α β₁ β₂ ε K g t 0 i j| ≤ (κ : ℝ) * (1 - β₁) * G_inf := by
  have hb1' : 0 ≤ 1 - β₁ := sub_nonneg.mpr hβ₁1.le; induction κ with
  | zero => simp
  | succ κ ih =>
    rw [localM_succ, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      pow_succ', show β₁ * localM mom sync x0 α β₁ β₂ ε K g t κ i j + (1 - β₁) * g t (κ + 1) i j -
        β₁ * β₁ ^ κ * localM mom sync x0 α β₁ β₂ ε K g t 0 i j =
        β₁ * (localM mom sync x0 α β₁ β₂ ε K g t κ i j -
          β₁ ^ κ * localM mom sync x0 α β₁ β₂ ε K g t 0 i j) + (1 - β₁) * g t (κ + 1) i j by ring]
    have h1 := abs_add_le (β₁ * (localM mom sync x0 α β₁ β₂ ε K g t κ i j -
      β₁ ^ κ * localM mom sync x0 α β₁ β₂ ε K g t 0 i j)) ((1 - β₁) * g t (κ + 1) i j)
    rw [abs_mul, abs_mul, abs_of_nonneg hβ₁0, abs_of_nonneg hb1'] at h1
    have h2 : β₁ * |localM mom sync x0 α β₁ β₂ ε K g t κ i j -
        β₁ ^ κ * localM mom sync x0 α β₁ β₂ ε K g t 0 i j| ≤ (κ : ℝ) * (1 - β₁) * G_inf :=
      (mul_le_mul_of_nonneg_left ih hβ₁0).trans (mul_le_of_le_one_left (by positivity) hβ₁1.le)
    have h3 := mul_le_mul_of_nonneg_left (hg.abs_apply_le t (κ + 1) i j) hb1'; push_cast; linarith

include hN hε

private theorem avg_norm_sq_localX_sub_bar_le_core (t : ℕ) {k K_max : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ K_max) :
    (1 / (N : ℝ)) * ∑ i : Fin N,
      ‖barLocalX mom sync x0 α β₁ β₂ ε K g t k - localX mom sync x0 α β₁ β₂ ε K g t k i‖ ^ 2 ≤
      (if mom = .restartZero then 0
        else (1 / 2 : ℝ) * α ^ 2 * β₁ ^ 2 * (K_max : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2) +
      2 * α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hb1' : 0 ≤ 1 - β₁ := sub_nonneg.mpr hβ₁1.le
  have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (K_max : ℝ) := Nat.cast_le.mpr (by omega)
  simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply]; rw [Finset.sum_comm, Finset.mul_sum]
  refine (Finset.sum_le_sum (g := fun _ ↦ (if mom = .restartZero then 0
      else (1 / 2 : ℝ) * α ^ 2 * β₁ ^ 2 * (K_max : ℝ) ^ 2 * G_inf ^ 2 / ε ^ 2) +
      2 * α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * G_inf ^ 2 / ε ^ 2) fun j _ ↦ ?_).trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    split_ifs <;> ring)
  let m0 : ℝ := (initLocalState mom (roundState mom sync x0 α β₁ β₂ ε K g t)).m j
  let a : Fin N → ℝ := fun i ↦ ∑ κ ∈ Finset.Icc 1 (k - 1),
    β₁ ^ κ * localEta mom sync x0 α β₁ β₂ ε K g t κ i j
  let b : Fin N → ℝ := fun i ↦ ∑ κ ∈ Finset.Icc 1 (k - 1),
    (localM mom sync x0 α β₁ β₂ ε K g t κ i j - β₁ ^ κ * m0) *
      localEta mom sync x0 α β₁ β₂ ε K g t κ i j
  set aBar : ℝ := (1 / (N : ℝ)) * ∑ i', a i'; set bBar : ℝ := (1 / (N : ℝ)) * ∑ i', b i'
  have hxi : ∀ i : Fin N, localX mom sync x0 α β₁ β₂ ε K g t k i j =
      (roundState mom sync x0 α β₁ β₂ ε K g t).x j - α * m0 * a i - α * b i := fun i ↦ by
    rw [localX_eq_roundState_x_sub_sum t hk1 i, PiLp.sub_apply, euclid_sum_apply]
    have hs : ∑ κ ∈ Finset.Icc 1 (k - 1), (α • hadamard (localM mom sync x0 α β₁ β₂ ε K g t κ i)
          (localEta mom sync x0 α β₁ β₂ ε K g t κ i)) j = α * m0 * a i + α * b i := by
      simp only [a, b, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [PiLp.smul_apply, hadamard_apply]; ring
    linarith
  have hdec : ∀ i : Fin N, barLocalX mom sync x0 α β₁ β₂ ε K g t k j -
      localX mom sync x0 α β₁ β₂ ε K g t k i j =
      α * m0 * (a i - aBar) + α * (b i - bBar) := fun i ↦ by
    rw [barLocalX_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply]
    simp_rw [hxi, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; dsimp only [aBar, bBar]; field_simp [hNpos.ne']; ring
  have hB : ∑ i : Fin N, (b i - bBar) ^ 2 ≤
      (N : ℝ) * ((K_max : ℝ) ^ 2 * (1 - β₁) * G_inf / ε) ^ 2 := by
    have hv : ∑ i : Fin N, (b i - bBar) ^ 2 = (∑ i : Fin N, (b i) ^ 2) - (N : ℝ) * bBar ^ 2 := by
      have hsb : ∑ i : Fin N, b i = (N : ℝ) * bBar := by simp only [bBar]; field_simp [hNpos.ne']
      simp_rw [show ∀ i, (b i - bBar) ^ 2 = (b i) ^ 2 - 2 * bBar * b i + bBar ^ 2 from fun _ ↦ by
        ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsb,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hbi : ∀ i : Fin N, |b i| ≤ (K_max : ℝ) ^ 2 * (1 - β₁) * G_inf / ε := fun i ↦
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun _ ↦
        (K_max : ℝ) * (1 - β₁) * G_inf / ε) fun κ hκ ↦ by
        rw [abs_mul]
        have hm : |localM mom sync x0 α β₁ β₂ ε K g t κ i j - β₁ ^ κ * m0| ≤
            (K_max : ℝ) * (1 - β₁) * G_inf :=
          (abs_localM_sub_pow_m0_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₂ := β₂)
            (ε := ε) (K := K) hβ₁0 hβ₁1 hG hg t κ i j).trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
                (by have := (Finset.mem_Icc.mp hκ).2; omega)) hb1') hG)
        have hth := localEta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
          (β₁ := β₁) (β₂ := β₂) (K := K) (g := g) hN hε t κ i j
        rw [abs_of_nonneg hth.1]
        exact (mul_le_mul hm hth.2 hth.1 (by positivity)).trans_eq (by ring))).trans (by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hk_le (by positivity)).trans_eq (by ring))
    have hsq : ∑ i : Fin N, (b i) ^ 2 ≤
        (N : ℝ) * ((K_max : ℝ) ^ 2 * (1 - β₁) * G_inf / ε) ^ 2 :=
      (Finset.sum_le_sum (g := fun _ ↦ ((K_max : ℝ) ^ 2 * (1 - β₁) * G_inf / ε) ^ 2) fun i _ ↦ by
        rw [← sq_abs (b i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbi i) 2).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    nlinarith [mul_nonneg hNpos.le (sq_nonneg bBar)]
  by_cases hmom : mom = .restartZero
  · subst hmom; simp only [ite_true, zero_add]
    have hs : ∑ i : Fin N, (barLocalX .restartZero sync x0 α β₁ β₂ ε K g t k j -
        localX .restartZero sync x0 α β₁ β₂ ε K g t k i j) ^ 2 =
        α ^ 2 * ∑ i : Fin N, (b i - bBar) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdec i, show m0 = 0 by simp [m0, initLocalState_m]]; ring
    rw [hs]
    have hbd := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (sq_nonneg α))
      (by positivity)).trans_eq (by field_simp [hNpos.ne', hε.ne'] : (1 / (N : ℝ)) * (α ^ 2 *
        ((N : ℝ) * ((K_max : ℝ) ^ 2 * (1 - β₁) * G_inf / ε) ^ 2)) =
        α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * G_inf ^ 2 / ε ^ 2)
    exact hbd.trans (by
      have hnn : 0 ≤ α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * G_inf ^ 2 / ε ^ 2 := by positivity
      nlinarith [show 2 * α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * G_inf ^ 2 / ε ^ 2 =
        2 * (α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * G_inf ^ 2 / ε ^ 2) by ring])
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hmom h).elim)]
    have hA : ∑ i : Fin N, (a i - aBar) ^ 2 ≤ (N : ℝ) * (β₁ * (K_max : ℝ) / ε) ^ 2 / 4 :=
      sum_sq_sub_avg_le_quarter hN (fun i ↦ Finset.sum_nonneg fun κ _ ↦
          mul_nonneg (pow_nonneg hβ₁0 κ) (localEta_nonneg_and_le hN hε t κ i j).1)
        (fun i ↦ (Finset.sum_le_sum (g := fun _ ↦ β₁ * (1 / ε)) fun κ hκ ↦ by
          have hκ1 : 1 ≤ κ := (Finset.mem_Icc.mp hκ).1
          have h1 : β₁ ^ κ ≤ β₁ := by
            rw [show κ = (κ - 1) + 1 by omega, pow_succ']
            exact mul_le_of_le_one_right hβ₁0 (pow_le_one₀ hβ₁0 hβ₁1.le)
          have h2 := localEta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
            (β₁ := β₁) (β₂ := β₂) (K := K) (g := g) hN hε t κ i j
          exact mul_le_mul h1 h2.2 h2.1 hβ₁0).trans (by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            exact (mul_le_mul_of_nonneg_right hk_le (by positivity)).trans_eq (by ring)))
    have hm0 : m0 ^ 2 ≤ G_inf ^ 2 := by
      rw [← sq_abs m0]; exact pow_le_pow_left₀ (abs_nonneg _) (by
        have h := abs_localM_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₂ := β₂)
          (ε := ε) (K := K) hN hβ₁0 hβ₁1 hG hg t 0 ⟨0, hN⟩ j; rwa [localM_zero] at h) 2
    have hsp : ∑ i : Fin N, (barLocalX mom sync x0 α β₁ β₂ ε K g t k j -
        localX mom sync x0 α β₁ β₂ ε K g t k i j) ^ 2 ≤
        2 * (α * m0) ^ 2 * ∑ i : Fin N, (a i - aBar) ^ 2 +
          2 * α ^ 2 * ∑ i : Fin N, (b i - bBar) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_; rw [hdec i]
      nlinarith [sq_nonneg (α * m0 * (a i - aBar) - α * (b i - bBar))]
    have hstep := mul_le_mul_of_nonneg_left
      (hsp.trans (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
        (mul_le_mul_of_nonneg_left hB (by positivity)))) (one_div_nonneg.mpr hNpos.le)
    calc _ ≤ (1 / (N : ℝ)) * (2 * (α * m0) ^ 2 * ((N : ℝ) * (β₁ * (K_max : ℝ) / ε) ^ 2 / 4) +
            2 * α ^ 2 * ((N : ℝ) * ((K_max : ℝ) ^ 2 * (1 - β₁) * G_inf / ε) ^ 2)) := hstep
      _ = (1 / 2 : ℝ) * α ^ 2 * β₁ ^ 2 * (K_max : ℝ) ^ 2 * m0 ^ 2 / ε ^ 2 +
          2 * α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * G_inf ^ 2 / ε ^ 2 := by
          field_simp [hNpos.ne', hε.ne']; ring
      _ ≤ _ := by gcongr

/-- Intra-round squared-norm drift of client iterate `localX t k i` from `(roundState t).x`. -/
theorem norm_sq_localX_sub_roundState_x_le (t : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ K t)
    (i : Fin N) :
    ‖localX mom sync x0 α β₁ β₂ ε K g t k i - (roundState mom sync x0 α β₁ β₂ ε K g t).x‖ ^ 2 ≤
      α ^ 2 * (K t : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 := by
  have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (K t : ℝ) := Nat.cast_le.mpr (by omega)
  refine (norm_sq_le_card_mul_sq (G := |α| * (K t : ℝ) * G_inf / ε) fun j ↦ ?_).trans_eq
    (by rw [div_pow, mul_pow, mul_pow, sq_abs]; ring)
  rw [PiLp.sub_apply, localX_eq_roundState_x_sub_sum t hk1 i, PiLp.sub_apply,
    sub_sub_cancel_left, abs_neg, euclid_sum_apply]
  calc _ ≤ ∑ _κ ∈ Finset.Icc 1 (k - 1), (|α| * G_inf / ε) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun κ _ ↦ by
          rw [PiLp.smul_apply, smul_eq_mul, hadamard_apply, abs_mul, abs_mul]
          have hm := abs_localM_le (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₂ := β₂)
            (ε := ε) (K := K) hN hβ₁0 hβ₁1 hG hg t κ i j
          have hth := localEta_nonneg_and_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
            (β₁ := β₁) (β₂ := β₂) (K := K) (g := g) hN hε t κ i j
          rw [abs_of_nonneg hth.1]
          have hpr := mul_le_mul_of_nonneg_left (mul_le_mul hm hth.2 hth.1 hG) (abs_nonneg α)
          exact hpr.trans_eq (by ring))
    _ = ((k - 1 : ℕ) : ℝ) * (|α| * G_inf / ε) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ ≤ (K t : ℝ) * (|α| * G_inf / ε) := mul_le_mul_of_nonneg_right hk_le (by positivity)
    _ = _ := by ring

/-- Intra-round squared-norm drift of `barLocalX t k` from the round-start iterate `x_t`. -/
theorem norm_sq_barLocalX_sub_roundState_x_le (t : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ K t) :
    ‖barLocalX mom sync x0 α β₁ β₂ ε K g t k - (roundState mom sync x0 α β₁ β₂ ε K g t).x‖ ^ 2 ≤
      α ^ 2 * (K t : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [show barLocalX mom sync x0 α β₁ β₂ ε K g t k - (roundState mom sync x0 α β₁ β₂ ε K g t).x =
    (1 / (N : ℝ)) • ∑ i : Fin N, (localX mom sync x0 α β₁ β₂ ε K g t k i -
      (roundState mom sync x0 α β₁ β₂ ε K g t).x) by
    ext j; simp only [barLocalX_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNpos.ne']]
  refine (norm_avg_sq_le _).trans ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦
      norm_sq_localX_sub_roundState_x_le hN hβ₁0 hβ₁1 hε hG hg t hk1 hk2 i)
    (by positivity)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hNpos.ne']

include hK

/-- Sharpened pointwise client-drift bound for general momentum strategy and adaptive schedule. -/
theorem avg_norm_sq_flatXBar_sub_flatX_le_sharp {T K_max : ℕ} (hK_max : ∀ t < T, K t ≤ K_max)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ cumSteps K T) :
    (1 / (N : ℝ)) * ∑ i : Fin N,
      ‖flatXBar mom sync x0 α β₁ β₂ ε K g r - flatX mom sync x0 α β₁ β₂ ε K g r i‖ ^ 2 ≤
      (1 / 2 : ℝ) * α ^ 2 * β₁ ^ 2 * (K_max : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 +
        2 * α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 := by
  set t := adapRound K r; set k := adapLocalStep K r
  have hdec : cumSteps K t + k = r := cumSteps_adapRound_add_adapLocalStep hr1
  have hk1 : 1 ≤ k := adapLocalStep_pos K r; have hk2 : k ≤ K t := adapLocalStep_le hK r
  rw [← hdec]; simp_rw [flatXBar_cumSteps_add hK t hk1 hk2, flatX_cumSteps_add hK t hk1 hk2]
  refine (avg_norm_sq_localX_sub_bar_le_core hN hβ₁0 hβ₁1 hε hG hg t hk1
    (hk2.trans (hK_max t (adapRound_lt_of_le_cumSteps hr1 hr2)))).trans ?_
  have h0 : 0 ≤ (1 / 2 : ℝ) * α ^ 2 * β₁ ^ 2 * (K_max : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 := by
    positivity
  split_ifs <;> linarith

/-- Pointwise client-drift bound matching the constant-factor form for general momentum. -/
theorem avg_norm_sq_flatXBar_sub_flatX_le {T K_max : ℕ} (hK_max : ∀ t < T, K t ≤ K_max)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ cumSteps K T) :
    (1 / (N : ℝ)) * ∑ i : Fin N,
      ‖flatXBar mom sync x0 α β₁ β₂ ε K g r - flatX mom sync x0 α β₁ β₂ ε K g r i‖ ^ 2 ≤
      2 * α ^ 2 * (K_max : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 +
        8 * α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 := by
  refine (avg_norm_sq_flatXBar_sub_flatX_le_sharp hN hK hβ₁0 hβ₁1 hε hG hg hK_max hr1 hr2).trans ?_
  refine sub_nonneg.mp ?_
  rw [show 2 * α ^ 2 * (K_max : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 +
        8 * α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 -
      ((1 / 2 : ℝ) * α ^ 2 * β₁ ^ 2 * (K_max : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 +
        2 * α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2) =
      (2 - (1 / 2 : ℝ) * β₁ ^ 2) * (α ^ 2 * (K_max : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2) +
        6 * (α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2) by ring]
  have hb2 : 0 ≤ 2 - (1 / 2 : ℝ) * β₁ ^ 2 := by linarith [pow_le_one₀ (n := 2) hβ₁0 hβ₁1.le]
  positivity

/-- Pointwise client-drift bound under `Monotone K` with `K (T - 1)`. -/
theorem avg_norm_sq_flatXBar_sub_flatX_le_of_mono (hmono : Monotone K) {T r : ℕ}
    (hr1 : 1 ≤ r) (hr2 : r ≤ cumSteps K T) :
    (1 / (N : ℝ)) * ∑ i : Fin N,
      ‖flatXBar mom sync x0 α β₁ β₂ ε K g r - flatX mom sync x0 α β₁ β₂ ε K g r i‖ ^ 2 ≤
      2 * α ^ 2 * (K (T - 1) : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 +
        8 * α ^ 2 * (K (T - 1) : ℝ) ^ 4 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 :=
  avg_norm_sq_flatXBar_sub_flatX_le hN hK hβ₁0 hβ₁1 hε hG hg (fun t ht ↦ hmono (by omega)) hr1 hr2

/-- Sharpened pointwise client-drift bound for momentum restart (`mom = .restartZero`). -/
theorem avg_norm_sq_flatXBar_sub_flatX_restartZero_le_sharp {T K_max : ℕ}
    (hK_max : ∀ t < T, K t ≤ K_max) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ cumSteps K T) :
    (1 / (N : ℝ)) * ∑ i : Fin N, ‖flatXBar .restartZero sync x0 α β₁ β₂ ε K g r -
        flatX .restartZero sync x0 α β₁ β₂ ε K g r i‖ ^ 2 ≤
      2 * α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 := by
  set t := adapRound K r; set k := adapLocalStep K r
  have hdec : cumSteps K t + k = r := cumSteps_adapRound_add_adapLocalStep hr1
  have hk1 : 1 ≤ k := adapLocalStep_pos K r; have hk2 : k ≤ K t := adapLocalStep_le hK r
  rw [← hdec]; simp_rw [flatXBar_cumSteps_add hK t hk1 hk2, flatX_cumSteps_add hK t hk1 hk2]
  simpa only [ite_true, zero_add] using avg_norm_sq_localX_sub_bar_le_core (mom := .restartZero)
    hN hβ₁0 hβ₁1 hε hG hg t hk1 (hk2.trans (hK_max t (adapRound_lt_of_le_cumSteps hr1 hr2)))

/-- Pointwise client-drift bound for momentum restart matching the constant-factor form. -/
theorem avg_norm_sq_flatXBar_sub_flatX_restartZero_le {T K_max : ℕ}
    (hK_max : ∀ t < T, K t ≤ K_max) {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ cumSteps K T) :
    (1 / (N : ℝ)) * ∑ i : Fin N, ‖flatXBar .restartZero sync x0 α β₁ β₂ ε K g r -
        flatX .restartZero sync x0 α β₁ β₂ ε K g r i‖ ^ 2 ≤
      8 * α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 := by
  refine (avg_norm_sq_flatXBar_sub_flatX_restartZero_le_sharp
    hN hK hβ₁0 hβ₁1 hε hG hg hK_max hr1 hr2).trans (sub_nonneg.mp ?_)
  rw [show 8 * α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 -
      2 * α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 =
      6 * (α ^ 2 * (K_max : ℝ) ^ 4 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2) by ring]
  positivity
end
end IterateIncrementsAndDrift

end Papers.arxiv_2309_09719
