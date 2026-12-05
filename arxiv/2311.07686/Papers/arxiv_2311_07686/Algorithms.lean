module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dogan Kutay Pekcan, Ender Ayanoglu,
   "Achieving Optimum Received Power with Elementwise Updates in the Least Number of Steps for
   Discrete-Phase RISs", arXiv:2311.07686 (v1), https://arxiv.org/abs/2311.07686, DOI:
   https://doi.org/10.1109/OJCOMS.2024.3386559. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2311_07686.OptimalityConditions
public import «Papers».arxiv_2311_07686.Periodicity

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# Incremental Boundary-Sweep Algorithms (Algorithms 1, 2, 3) and Global Optimality

Formalization of Algorithms 1, 2, and 3, their incremental state-update invariants, the optimality
cone lemma for $h_0 \ne 0$, the Appendix B blocked-link offset identity, global optimality of all
three algorithms (including $D - 1$ step truncation when $h_0 = 0$), and the no-sort boundary
sweep equivalence (`arXiv:2311.07686v1`).

## Main declarations

- `updateOffset_zero_eq_sub_pi_div_K`: Appendix B $h_0 = 0$ update-offset identity.
- `leftPhaseIdx_eq_of_exp_eq`, `arcPhaseAt_optUnitPhase_receivedPower`: unit-circle invariance of
  left-limit discrete phase selection and received power equality at optimal direction.
- `AlgState`, `algInitState`, `algStep`, `algRunState`: incremental state-update engine with
  gain-update, argmax, and arc-walk invariants.
- `exists_angle_optUnitDir_mem_Ioo`: cone bound $|\arg(g^* e^{-j\alpha_0})| < \pi/K$ when
  $h_0 \ne 0$ and $K \ge 2$.
- `alg1Config`, `alg1Config_optimal`, `alg3Config`, `alg3Config_optimal`, `alg3ConfigFull`,
  `alg3ConfigFull_optimal`, `alg2Order`, `alg2Candidates`, `alg2Config`,
  `alg2Config_eq_alg3Config_of_distinct`, `alg2Config_optimal`,
  `alg2Config_optimal_of_card_le_one`: Algorithms 1, 2, 3 and their global optimality.
- `arcPhaseAt_boundaryAngle_self`, `arcPhaseAt_boundaryAngle_range_eq`,
  `noSort_boundary_sweep_optimal`, `exists_boundaryAngle_optimal`: no-sort boundary sweep.

## Source correspondence

- `algorithm.tex` (`\label{alg:alg2}`)
- `Nsteps.tex` (`\label{alg:alg31}`)
- `fewerthanNsteps.tex` (`\label{alg:alg32}`)
- `ConvergenceToOptimality.tex`
- `computationalcomplexity.tex`
- `appendixb.tex`
-/

public section
noncomputable section

namespace Papers.arxiv_2311_07686

open Complex Real

/-! ### Helper Lemmas and Left-Limit Unit-Circle Invariance -/

private lemma sortedLambdas_length_pos {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (α : Fin N → ℝ) :
    0 < (sortedLambdas K α).length := by
  have hmem : reducedPhase K (α ⟨0, hN⟩) ∈ sortedGammas K α := by
    rw [mem_sortedGammas, reducedClasses_def]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, hN⟩ : Fin N))
  rw [sortedLambdas_length hK α]
  exact Nat.mul_pos (List.length_pos_of_mem hmem) hK

private lemma sortedGammas_length_pos {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (α : Fin N → ℝ) :
    0 < (sortedGammas K α).length := by
  have hL := sortedLambdas_length_pos hK hN α
  rw [sortedLambdas_length hK α] at hL
  exact Nat.pos_of_mul_pos_right hL

private lemma cycLambda_add_int_mul_L {N : ℕ} (K : ℕ) (α : Fin N → ℝ)
    (hL : 0 < (sortedLambdas K α).length) (m q : ℤ) :
    cycLambda K α (m + q * (sortedLambdas K α).length) =
      cycLambda K α m + (q : ℝ) * (2 * Real.pi) := by
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [show m + ((q : ℤ) + 1) * (sortedLambdas K α).length =
        (m + q * (sortedLambdas K α).length) + (sortedLambdas K α).length by ring,
      cycLambda_add_L K α _ hL, ih]
    push_cast; ring
  | pred q ih =>
    have hstep := cycLambda_add_L K α (m + (-(q : ℤ) - 1) * (sortedLambdas K α).length) hL
    rw [show m + (-(q : ℤ) - 1) * (sortedLambdas K α).length + (sortedLambdas K α).length =
      m + -(q : ℤ) * (sortedLambdas K α).length by ring, ih] at hstep
    push_cast at hstep ⊢; linarith

private lemma cycLambda_neg_one_lt_zero {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (α : Fin N → ℝ) :
    cycLambda K α (-1) < 0 := by
  set L := (sortedLambdas K α).length
  have hL : 0 < L := sortedLambdas_length_pos hK hN α
  have hL1 : L - 1 < L := Nat.sub_lt hL zero_lt_one
  have hadd := cycLambda_add_L K α (-1) hL
  rw [show (-1 : ℤ) + (L : ℤ) = ((L - 1 : ℕ) : ℤ) by omega, cycLambda_nat K α hL1] at hadd
  linarith [(mem_boundaryAnglesSet_Ico K α ((mem_sortedLambdas K α).mp (List.getElem_mem hL1))).2]

private lemma zero_le_cycLambda_zero {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (α : Fin N → ℝ) :
    0 ≤ cycLambda K α 0 := by
  have hL : 0 < (sortedLambdas K α).length := sortedLambdas_length_pos hK hN α
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, cycLambda_nat K α hL]
  exact (mem_boundaryAnglesSet_Ico K α ((mem_sortedLambdas K α).mp (List.getElem_mem hL))).1

private lemma exp_realMod_two_pi (a : ℝ) :
    Circle.exp (realMod (2 * Real.pi) a) = Circle.exp a := by
  ext
  rw [Circle.coe_exp, Circle.coe_exp, ← unitPhasor_def, ← unitPhasor_def,
    unitPhasor_realMod_two_pi]

private lemma pairwise_lt_eq_of_subset {L₁ L₂ : List ℝ} (h1 : L₁.Pairwise (· < ·))
    (h2 : L₂.Pairwise (· < ·)) (hsub : L₁.toFinset ⊆ L₂.toFinset)
    (hlen : L₂.length ≤ L₁.length) : L₁ = L₂ := by
  have hn1 := (h1.imp ne_of_lt).nodup; have hn2 := (h2.imp ne_of_lt).nodup
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ a b ↦ le_antisymm a b) (h1.imp le_of_lt)
    (h2.imp le_of_lt) (List.perm_of_nodup_nodup_toFinset_eq hn1 hn2 <|
      Finset.eq_of_subset_of_card_le hsub (by
        rwa [List.toFinset_card_of_nodup hn1, List.toFinset_card_of_nodup hn2]))

private lemma leftStepIdx_add_int_mul_two_pi {K : ℕ} (hK : 0 < K) (α ϕ : ℝ) (m : ℤ) :
    leftStepIdx K α (ϕ + (m : ℝ) * (2 * Real.pi)) = leftStepIdx K α ϕ + m * (K : ℤ) := by
  have hω : phaseStep K ≠ 0 := (phaseStep_pos hK).ne'
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [leftStepIdx_def, leftStepIdx_def, show (ϕ + (m : ℝ) * (2 * Real.pi) - α) / phaseStep K -
      1 / 2 = ((ϕ - α) / phaseStep K - 1 / 2) + ((m * (K : ℤ) : ℤ) : ℝ) by
    rw [phaseStep_def]; push_cast; field_simp; ring, Int.ceil_add_intCast]

/-- Appendix B $h_0 = 0$ offset identity (`appendixb.tex:45-46`):
$(\alpha - \pi/K) \bmod \omega = (\alpha + \pi/K) \bmod \omega =
\text{updateOffset } K\ 0\ \alpha$. -/
theorem updateOffset_zero_eq_sub_pi_div_K {K : ℕ} (hK : 0 < K) (α : ℝ) :
    realMod (phaseStep K) (α - Real.pi / K) = updateOffset K 0 α := by
  rw [updateOffset_def, realMod_eq_iff_exists_int (phaseStep_pos hK)]
  exact ⟨-1, by rw [phaseStep_def]; push_cast; ring⟩

/-- `leftPhaseIdx` depends only on `Circle.exp ψ`. -/
lemma leftPhaseIdx_eq_of_exp_eq {K : ℕ} (hK : 0 < K) (α : ℝ) {ψ₁ ψ₂ : ℝ}
    (h : Circle.exp ψ₁ = Circle.exp ψ₂) :
    leftPhaseIdx K hK α ψ₁ = leftPhaseIdx K hK α ψ₂ := by
  obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.mp h
  apply Fin.ext
  rw [leftPhaseIdx_def, leftPhaseIdx_def, leftStepIdx_add_int_mul_two_pi hK α ψ₂ m]
  simp [Int.natMod, Int.add_mul_emod_self_right]

/-- `arcPhaseAt` depends only on `Circle.exp ψ`. -/
lemma arcPhaseAt_eq_of_exp_eq {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) {ψ₁ ψ₂ : ℝ}
    (h : Circle.exp ψ₁ = Circle.exp ψ₂) :
    arcPhaseAt K hK α ψ₁ = arcPhaseAt K hK α ψ₂ := by
  ext n; rw [arcPhaseAt_apply, arcPhaseAt_apply, leftPhaseIdx_eq_of_exp_eq hK (α n) h]

/-- For $K \ge 2$ and an optimal configuration $k^*$ with nonzero gain $g^*$, any angle $\psi$
with $e^{j\psi} = g^* / |g^*|$ recovers the exact same received power under `arcPhaseAt`. -/
theorem arcPhaseAt_optUnitPhase_receivedPower {N K : ℕ} (hK : 2 ≤ K) {h₀ : ℂ} {h : Fin N → ℂ}
    {kStar : Fin N → Fin K} (hk : IsOptimalPhaseConfig K h₀ h kStar)
    (hg : receivedGain h₀ h (configPhases K kStar) ≠ 0) {ψ : ℝ}
    (hψ : Circle.exp ψ = optUnitDirCircle (receivedGain h₀ h (configPhases K kStar)) hg) :
    receivedPower h₀ h (arcPhaseAt K (by omega) (chanPhase h) ψ) =
      receivedPower h₀ h (configPhases K kStar) := by
  set gStar := receivedGain h₀ h (configPhases K kStar)
  have hexp := hψ.trans (optUnitDirCircle_eq_exp gStar hg)
  have hgain : receivedGain h₀ h (arcPhaseAt K (by omega) (chanPhase h) ψ) = gStar := by
    rw [receivedGain_def, cascadedGain_def, show gStar = receivedGain h₀ h (configPhases K kStar)
      from rfl, receivedGain_def, cascadedGain_def]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hn : h n = 0
    · simp [hn]
    · have hleft := (leftPhaseIdx_eq_of_exp_eq (by omega) (chanPhase h n) hexp).trans
        (optimal_eq_leftPhaseIdx hK hk hg hn).symm
      rw [arcPhaseAt_apply, configPhases_apply, hleft]
  rw [receivedPower_def, receivedPower_def, hgain]

/-! ### Generic Incremental Boundary-Sweep Engine -/

/-- State of the incremental boundary-sweep loop: current phase indices `kCur`, current total
channel gain `gCur`, running maximum norm `absGMax`, and best phase indices `kBest`. -/
structure AlgState (N K : ℕ) where
  /-- Current discrete phase index vector. -/
  kCur : Fin N → Fin K
  /-- Current complex received channel gain. -/
  gCur : ℂ
  /-- Running maximum of `‖gCur‖`. -/
  absGMax : ℝ
  /-- Discrete phase index vector achieving `absGMax`. -/
  kBest : Fin N → Fin K

/-- Initial state of the incremental boundary-sweep loop at phase configuration `k₀`. -/
def algInitState {N K : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (k₀ : Fin N → Fin K) : AlgState N K :=
  let g₀ := receivedGain h₀ h (configPhases K k₀)
  ⟨k₀, g₀, ‖g₀‖, k₀⟩

theorem algInitState_def {N K : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (k₀ : Fin N → Fin K) :
    algInitState h₀ h k₀ =
      ⟨k₀, receivedGain h₀ h (configPhases K k₀),
        ‖receivedGain h₀ h (configPhases K k₀)‖, k₀⟩ := by
  unfold algInitState; rfl

@[simp] lemma algInitState_kCur {N K : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (k₀ : Fin N → Fin K) :
    (algInitState h₀ h k₀).kCur = k₀ := by unfold algInitState; rfl
@[simp] lemma algInitState_gCur {N K : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (k₀ : Fin N → Fin K) :
    (algInitState h₀ h k₀).gCur = receivedGain h₀ h (configPhases K k₀) := by
  unfold algInitState; rfl
@[simp] lemma algInitState_absGMax {N K : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (k₀ : Fin N → Fin K) :
    (algInitState h₀ h k₀).absGMax = ‖receivedGain h₀ h (configPhases K k₀)‖ := by
  unfold algInitState; rfl
@[simp] lemma algInitState_kBest {N K : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (k₀ : Fin N → Fin K) :
    (algInitState h₀ h k₀).kBest = k₀ := by unfold algInitState; rfl

/-- Single incremental step of the boundary-sweep loop on active element set `A`. -/
def algStep {N K : ℕ} (hK : 0 < K) (h : Fin N → ℂ) (A : Finset (Fin N))
    (st : AlgState N K) : AlgState N K :=
  let kNext : Fin N → Fin K := fun n ↦
    if n ∈ A then ⟨((st.kCur n : ℕ) + 1) % K, Nat.mod_lt _ hK⟩ else st.kCur n
  let gNext : ℂ := st.gCur +
    ∑ n ∈ A, h n *
      (unitPhasor (discretePhase K (kNext n)) - unitPhasor (discretePhase K (st.kCur n)))
  if st.absGMax < ‖gNext‖ then ⟨kNext, gNext, ‖gNext‖, kNext⟩
  else ⟨kNext, gNext, st.absGMax, st.kBest⟩

theorem algStep_def {N K : ℕ} (hK : 0 < K) (h : Fin N → ℂ) (A : Finset (Fin N))
    (st : AlgState N K) :
    algStep hK h A st =
      let kNext : Fin N → Fin K := fun n ↦
        if n ∈ A then ⟨((st.kCur n : ℕ) + 1) % K, Nat.mod_lt _ hK⟩ else st.kCur n
      let gNext : ℂ := st.gCur +
        ∑ n ∈ A, h n *
          (unitPhasor (discretePhase K (kNext n)) - unitPhasor (discretePhase K (st.kCur n)))
      if st.absGMax < ‖gNext‖ then ⟨kNext, gNext, ‖gNext‖, kNext⟩
      else ⟨kNext, gNext, st.absGMax, st.kBest⟩ := by
  unfold algStep; rfl

@[simp] lemma algStep_kCur {N K : ℕ} (hK : 0 < K) (h : Fin N → ℂ) (A : Finset (Fin N))
    (st : AlgState N K) (n : Fin N) :
    (algStep hK h A st).kCur n =
      if n ∈ A then ⟨((st.kCur n : ℕ) + 1) % K, Nat.mod_lt _ hK⟩ else st.kCur n := by
  rw [algStep_def]; dsimp only; split <;> rfl

@[simp] lemma algStep_gCur {N K : ℕ} (hK : 0 < K) (h : Fin N → ℂ) (A : Finset (Fin N))
    (st : AlgState N K) :
    (algStep hK h A st).gCur = st.gCur +
      ∑ n ∈ A, h n *
        (unitPhasor (discretePhase K ((algStep hK h A st).kCur n)) -
          unitPhasor (discretePhase K (st.kCur n))) := by
  have hk_eq : ∀ n, (algStep hK h A st).kCur n =
      if n ∈ A then ⟨((st.kCur n : ℕ) + 1) % K, Nat.mod_lt _ hK⟩ else st.kCur n :=
    algStep_kCur hK h A st
  conv_lhs => rw [algStep_def]; dsimp only
  simp_rw [hk_eq]
  split <;> rfl

lemma algStep_absGMax {N K : ℕ} (hK : 0 < K) (h : Fin N → ℂ) (A : Finset (Fin N))
    (st : AlgState N K) :
    (algStep hK h A st).absGMax = max st.absGMax ‖(algStep hK h A st).gCur‖ := by
  rw [algStep_def]
  dsimp only
  by_cases hlt : st.absGMax < ‖st.gCur + ∑ n ∈ A, h n *
      (unitPhasor (discretePhase K
        (if n ∈ A then ⟨((st.kCur n : ℕ) + 1) % K, Nat.mod_lt _ hK⟩ else st.kCur n)) -
        unitPhasor (discretePhase K (st.kCur n)))‖
  · simp only [hlt, ↓reduceIte]
    exact (max_eq_right hlt.le).symm
  · simp only [hlt, ↓reduceIte]
    exact (max_eq_left (not_lt.mp hlt)).symm

lemma algStep_kBest {N K : ℕ} (hK : 0 < K) (h : Fin N → ℂ) (A : Finset (Fin N))
    (st : AlgState N K) :
    (algStep hK h A st).kBest =
      if st.absGMax < ‖(algStep hK h A st).gCur‖ then (algStep hK h A st).kCur
      else st.kBest := by
  rw [algStep_def]
  dsimp only
  by_cases hlt : st.absGMax < ‖st.gCur + ∑ n ∈ A, h n *
      (unitPhasor (discretePhase K
        (if n ∈ A then ⟨((st.kCur n : ℕ) + 1) % K, Nat.mod_lt _ hK⟩ else st.kCur n)) -
        unitPhasor (discretePhase K (st.kCur n)))‖
  · simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]

/-- Run `steps` iterations of `algStep` along active-set sequence `S`. -/
def algRunState {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (S : ℕ → Finset (Fin N)) (k₀ : Fin N → Fin K) : ℕ → AlgState N K
  | 0 => algInitState h₀ h k₀
  | r + 1 => algStep hK h (S r) (algRunState hK h₀ h S k₀ r)

@[simp] theorem algRunState_zero {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (S : ℕ → Finset (Fin N)) (k₀ : Fin N → Fin K) :
    algRunState hK h₀ h S k₀ 0 = algInitState h₀ h k₀ := by
  conv_lhs => unfold algRunState

@[simp] theorem algRunState_succ {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (S : ℕ → Finset (Fin N)) (k₀ : Fin N → Fin K) (r : ℕ) :
    algRunState hK h₀ h S k₀ (r + 1) = algStep hK h (S r) (algRunState hK h₀ h S k₀ r) := by
  conv_lhs => unfold algRunState

/-- Incremental gain invariant: at every step `r`, `gCur` equals the received gain of `kCur`. -/
theorem algRunState_gCur {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (S : ℕ → Finset (Fin N)) (k₀ : Fin N → Fin K) (r : ℕ) :
    (algRunState hK h₀ h S k₀ r).gCur =
      receivedGain h₀ h (configPhases K (algRunState hK h₀ h S k₀ r).kCur) := by
  induction r with
  | zero => simp
  | succ r ih =>
    set st := algRunState hK h₀ h S k₀ r
    set st' := algStep hK h (S r) st
    have hdiff : receivedGain h₀ h (configPhases K st'.kCur) -
        receivedGain h₀ h (configPhases K st.kCur) = ∑ n ∈ S r, h n *
          (unitPhasor (discretePhase K (st'.kCur n)) -
            unitPhasor (discretePhase K (st.kCur n))) := by
      rw [receivedGain_def, receivedGain_def, cascadedGain_def, cascadedGain_def,
        add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      have hcon : ∑ n : Fin N, (h n * unitPhasor (configPhases K st'.kCur n) -
          h n * unitPhasor (configPhases K st.kCur n)) = ∑ n : Fin N, h n *
          (unitPhasor (discretePhase K (st'.kCur n)) - unitPhasor (discretePhase K (st.kCur n))) :=
        Finset.sum_congr rfl fun n _ ↦ by rw [configPhases_apply, configPhases_apply, mul_sub]
      rw [hcon]
      refine (Finset.sum_subset (Finset.subset_univ (S r)) fun n _ hnA ↦ ?_).symm
      simp only [st', algStep_kCur, ite_eq_right_iff.mpr (fun h ↦ absurd h hnA), sub_self, mul_zero]
    rw [algRunState_succ]
    change st'.gCur = receivedGain h₀ h (configPhases K st'.kCur)
    rw [algStep_gCur, ih]
    linear_combination -hdiff

/-- Argmax equality invariant: `absGMax` equals `‖receivedGain h₀ h (configPhases K kBest)‖`. -/
theorem algRunState_absGMax_eq {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (S : ℕ → Finset (Fin N)) (k₀ : Fin N → Fin K) (r : ℕ) :
    (algRunState hK h₀ h S k₀ r).absGMax =
      ‖receivedGain h₀ h (configPhases K (algRunState hK h₀ h S k₀ r).kBest)‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [algRunState_succ, algStep_absGMax, algStep_kBest]
    split_ifs with hlt
    · rw [max_eq_right hlt.le, ← algRunState_succ, algRunState_gCur]
    · rw [max_eq_left (not_lt.mp hlt), ih]

/-- Argmax monotonicity invariant: for every `j ≤ r`, `‖g_j‖ ≤ absgmax_r`. -/
theorem algRunState_norm_le_absGMax {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (S : ℕ → Finset (Fin N)) (k₀ : Fin N → Fin K) {j r : ℕ} (hj : j ≤ r) :
    ‖(algRunState hK h₀ h S k₀ j).gCur‖ ≤ (algRunState hK h₀ h S k₀ r).absGMax := by
  induction r with
  | zero => obtain rfl := Nat.le_zero.mp hj; simp
  | succ r ih =>
    rw [algRunState_succ, algStep_absGMax]
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact le_max_right _ _
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) (le_max_left _ _)

/-- For every `j ≤ steps`, `receivedPower` at step `j` is at most that at `kBest`. -/
theorem algRunState_receivedPower_le_best {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (S : ℕ → Finset (Fin N)) (k₀ : Fin N → Fin K) {j steps : ℕ} (hj : j ≤ steps) :
    receivedPower h₀ h (configPhases K (algRunState hK h₀ h S k₀ j).kCur) ≤
      receivedPower h₀ h (configPhases K (algRunState hK h₀ h S k₀ steps).kBest) := by
  have hnorm := algRunState_norm_le_absGMax hK h₀ h S k₀ hj
  rw [algRunState_gCur, algRunState_absGMax_eq] at hnorm
  rw [receivedPower_def, receivedPower_def]
  exact sq_le_sq' (by linarith [norm_nonneg (receivedGain h₀ h (configPhases K
    (algRunState hK h₀ h S k₀ j).kCur))]) hnorm

/-- `kBest` at step `r` always equals `kCur` at some index `j ≤ r`. -/
lemma algRunState_exists_kBest_eq_kCur {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (S : ℕ → Finset (Fin N)) (k₀ : Fin N → Fin K) (r : ℕ) :
    ∃ j ≤ r, (algRunState hK h₀ h S k₀ r).kBest = (algRunState hK h₀ h S k₀ j).kCur := by
  induction r with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ r ih =>
    rw [algRunState_succ, algStep_kBest]
    split_ifs
    · exact ⟨r + 1, le_rfl, rfl⟩
    · obtain ⟨j, hj, heq⟩ := ih; exact ⟨j, Nat.le_succ_of_le hj, heq⟩

/-- Arc-walk invariant: when `ϕ₀ ∈ (λ_{i₀-1}, λ_{i₀}]` and `S r = activeAtLambda K α λ_{i₀+r}`,
at every step `r ≤ steps`, `kCur` matches `leftPhaseIdx` at `arcSampleAngle K α (i₀ + r)`. -/
theorem algRunState_arcWalk {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (h₀ : ℂ) (h : Fin N → ℂ)
    (α : Fin N → ℝ) (S : ℕ → Finset (Fin N)) (i₀ : ℤ) (ϕ₀ : ℝ) (steps : ℕ)
    (hi₀1 : cycLambda K α (i₀ - 1) < ϕ₀) (hi₀2 : ϕ₀ ≤ cycLambda K α i₀)
    (hS : ∀ r < steps, S r = activeAtLambda K α (cycLambda K α (i₀ + (r : ℤ)))) :
    ∀ r ≤ steps,
      ((algRunState hK h₀ h S (fun n ↦ leftPhaseIdx K hK (α n) ϕ₀) r).kCur =
        fun n ↦ leftPhaseIdx K hK (α n) (arcSampleAngle K α (i₀ + (r : ℤ)))) ∧
      configPhases K (algRunState hK h₀ h S (fun n ↦ leftPhaseIdx K hK (α n) ϕ₀) r).kCur =
        arcPhaseAt K hK α (arcSampleAngle K α (i₀ + (r : ℤ))) := by
  have hLpos := sortedLambdas_length_pos hK hN α
  have hmono := cycLambda_strictMono K α hLpos
  intro r hr
  have hk_eq : (algRunState hK h₀ h S (fun n ↦ leftPhaseIdx K hK (α n) ϕ₀) r).kCur =
      fun n ↦ leftPhaseIdx K hK (α n) (arcSampleAngle K α (i₀ + (r : ℤ))) := by
    induction r with
    | zero =>
      ext1 n
      have hpt := congrFun (arcPhaseAt_eq_arcSampleAngle hK α i₀ hi₀1 hi₀2) n
      rw [arcPhaseAt_apply, arcPhaseAt_apply] at hpt
      simpa using discretePhase_injective hK hpt
    | succ r ih =>
      have ihr := ih (Nat.le_of_lt hr)
      set μ₀ := arcSampleAngle K α (i₀ + (r : ℤ))
      set lam := cycLambda K α (i₀ + (r : ℤ))
      set μ₁ := arcSampleAngle K α (i₀ + ((r + 1 : ℕ) : ℤ))
      have hμ₀ := arcSampleAngle_mem_Ioo K α hLpos (i₀ + (r : ℤ))
      have hμ₁ := arcSampleAngle_mem_Ioo K α hLpos (i₀ + ((r + 1 : ℕ) : ℤ))
      rw [show i₀ + ((r + 1 : ℕ) : ℤ) - 1 = i₀ + (r : ℤ) by push_cast; ring] at hμ₁
      have honly : ∀ n : Fin N, ∀ m : ℤ, boundaryAngle K (α n) m ∈ Set.Icc μ₀ μ₁ →
          boundaryAngle K (α n) m = lam := fun n m hmem ↦ by
        obtain ⟨idx, hidx⟩ := boundaryAngle_mem_range_cycLambda hK α n m
        rw [← hidx] at hmem ⊢
        have hlt1 := hmono.lt_iff_lt.mp (lt_of_lt_of_le hμ₀.1 hmem.1)
        have hlt2 := hmono.lt_iff_lt.mp (lt_of_le_of_lt hmem.2 hμ₁.2)
        rw [show idx = i₀ + (r : ℤ) by omega]
      have hstep := arcPhaseAt_step hK α hμ₀.2 hμ₁.1 honly
      ext1 n
      rw [algRunState_succ, algStep_kCur, hS r hr, ihr]
      split_ifs with hn
      · exact Fin.ext ((hstep.1 n hn).2.1.symm)
      · exact (hstep.2 n hn).2.1.symm
  exact ⟨hk_eq, funext fun n ↦ by rw [configPhases_apply, hk_eq, arcPhaseAt_apply]⟩

/-! ### Global Optimality Bridge and Core Cone Lemma (`h₀ ≠ 0`, `K ≥ 2`) -/

private lemma receivedPower_arcSampleAngle_add_int_mul_D {N K : ℕ} (hK : 0 < K) (hN : 0 < N)
    (h : Fin N → ℂ) (α : Fin N → ℝ) (l q : ℤ) :
    ‖cascadedGain h (arcPhaseAt K hK α
        (arcSampleAngle K α (l + q * (sortedGammas K α).length)))‖ =
      ‖cascadedGain h (arcPhaseAt K hK α (arcSampleAngle K α l))‖ := by
  set D := (sortedGammas K α).length
  have hper := (cascadedGain_norm_period_D hK h α).2 hN
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih => rw [show l + ((q : ℤ) + 1) * D = (l + q * D) + D by ring, hper, ih]
  | pred q ih =>
    have hstep := hper (l + (-(q : ℤ) - 1) * D)
    rw [show (l + (-(q : ℤ) - 1) * D) + D = l + -(q : ℤ) * D by ring, ih] at hstep
    exact hstep.symm

/-- Global optimality criterion from covering `arcSampleAngle` over `[i₀, i₀ + steps]`. -/
theorem receivedPower_best_ge_of_forall_arc {N K : ℕ} (hK : 0 < K) (_hN : 0 < N)
    {h₀ : ℂ} {h : Fin N → ℂ} {kBest : Fin N → Fin K} {i₀ : ℤ} {steps : ℕ}
    (hbest : ∀ r ≤ steps,
      receivedPower h₀ h
        (arcPhaseAt K hK (chanPhase h) (arcSampleAngle K (chanPhase h) (i₀ + (r : ℤ)))) ≤
        receivedPower h₀ h (configPhases K kBest))
    (hcover : ∀ (kStar : Fin N → Fin K), IsOptimalPhaseConfig K h₀ h kStar →
      receivedGain h₀ h (configPhases K kStar) ≠ 0 →
        ∃ r ≤ steps,
          receivedPower h₀ h
            (arcPhaseAt K hK (chanPhase h) (arcSampleAngle K (chanPhase h) (i₀ + (r : ℤ)))) =
            receivedPower h₀ h (configPhases K kStar)) :
    IsOptimalPhaseConfig K h₀ h kBest := by
  by_cases hK2 : 2 ≤ K
  · obtain ⟨kStar, hkStar⟩ := exists_isOptimalPhaseConfig hK h₀ h
    rw [isOptimalPhaseConfig_def]
    intro k'
    have hopt := (isOptimalPhaseConfig_def ..).mp hkStar k'
    by_cases hg : receivedGain h₀ h (configPhases K kStar) = 0
    · have h0 : receivedPower h₀ h (configPhases K kStar) = 0 := by
        rw [receivedPower_def, hg, norm_zero, sq, mul_zero]
      have hnn : 0 ≤ receivedPower h₀ h (configPhases K kBest) := by
        rw [receivedPower_def]; positivity
      linarith
    · obtain ⟨r, hr, heq⟩ := hcover kStar hkStar hg
      exact le_trans hopt (heq ▸ hbest r hr)
  · have hK1 : K = 1 := by omega
    subst hK1
    rw [isOptimalPhaseConfig_def]
    intro k'
    rw [show k' = kBest by funext n; exact Subsingleton.elim _ _]

private lemma receivedPower_cover_of_window {N K : ℕ} (hK : 2 ≤ K) (hN : 0 < N)
    {h₀ : ℂ} {h : Fin N → ℂ} {kStar : Fin N → Fin K} (hk : IsOptimalPhaseConfig K h₀ h kStar)
    (hg : receivedGain h₀ h (configPhases K kStar) ≠ 0) {i₀ : ℤ} {steps : ℕ} {ψ : ℝ}
    (hψ_exp : Circle.exp ψ = optUnitDirCircle (receivedGain h₀ h (configPhases K kStar)) hg)
    (hψ_lo : cycLambda K (chanPhase h) (i₀ - 1) < ψ)
    (hψ_hi : ψ ≤ cycLambda K (chanPhase h) (i₀ + (steps : ℤ))) :
    ∃ r ≤ steps,
      receivedPower h₀ h
        (arcPhaseAt K (by omega) (chanPhase h)
          (arcSampleAngle K (chanPhase h) (i₀ + (r : ℤ)))) =
        receivedPower h₀ h (configPhases K kStar) := by
  have hKpos : 0 < K := by omega
  have hmono :=
    cycLambda_strictMono K (chanPhase h) (sortedLambdas_length_pos hKpos hN (chanPhase h))
  obtain ⟨j, ⟨hj1, hj2⟩, _⟩ := exists_cycLambda_window hKpos hN (chanPhase h) ψ
  have hij : i₀ ≤ j := by_contra fun hlt ↦ by linarith [hmono.monotone (show j ≤ i₀ - 1 by omega)]
  have hji : j ≤ i₀ + (steps : ℤ) := by_contra fun hlt ↦ by
    linarith [hmono.monotone (show i₀ + (steps : ℤ) ≤ j - 1 by omega)]
  refine ⟨(j - i₀).toNat, by omega, ?_⟩
  rw [show i₀ + ((j - i₀).toNat : ℤ) = j by omega,
    ← arcPhaseAt_eq_arcSampleAngle hKpos (chanPhase h) j hj1 hj2]
  exact arcPhaseAt_optUnitPhase_receivedPower hK hk hg hψ_exp

private lemma receivedPower_cover_of_period_D_zero {N K : ℕ} (hK : 2 ≤ K) (hN : 0 < N)
    {h : Fin N → ℂ} {kStar : Fin N → Fin K} (hk : IsOptimalPhaseConfig K 0 h kStar)
    (hg : receivedGain 0 h (configPhases K kStar) ≠ 0) {i₀ : ℤ} {steps : ℕ}
    (hsteps : (sortedGammas K (chanPhase h)).length - 1 ≤ steps) :
    ∃ r ≤ steps,
      receivedPower 0 h
        (arcPhaseAt K (by omega) (chanPhase h)
          (arcSampleAngle K (chanPhase h) (i₀ + (r : ℤ)))) =
        receivedPower 0 h (configPhases K kStar) := by
  have hKpos : 0 < K := by omega
  set α := chanPhase h; set D := (sortedGammas K α).length
  have hDpos : 0 < D := sortedGammas_length_pos hKpos hN α
  obtain ⟨j, ⟨hj1, hj2⟩, _⟩ := exists_cycLambda_window hKpos hN α
    (optUnitPhase (receivedGain 0 h (configPhases K kStar)))
  set r : ℕ := (j - i₀).natMod D; set q : ℤ := (j - i₀) / (D : ℤ)
  have hj_eq : j = (i₀ + (r : ℤ)) + q * (D : ℤ) := by
    have hmod : ((r : ℕ) : ℤ) = (j - i₀) % (D : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hDpos.ne'))
    linarith [Int.ediv_mul_add_emod (j - i₀) (D : ℤ)]
  have hper := receivedPower_arcSampleAngle_add_int_mul_D hKpos hN h α (i₀ + (r : ℤ)) q
  rw [← hj_eq] at hper
  refine ⟨r, Nat.le_trans (Nat.le_pred_of_lt (Int.natMod_lt hDpos.ne')) hsteps, ?_⟩
  rw [receivedPower_def, receivedGain_def, zero_add, ← hper, ← zero_add (cascadedGain h _),
    ← receivedGain_def, ← receivedPower_def, ← arcPhaseAt_eq_arcSampleAngle hKpos α j hj1 hj2]
  exact arcPhaseAt_optUnitPhase_receivedPower hK hk hg
    (optUnitDirCircle_eq_exp (receivedGain 0 h (configPhases K kStar)) hg).symm

private lemma receivedPower_cover_alg1 {N K : ℕ} (hK : 0 < K) (hN : 0 < N)
    {h₀ : ℂ} {h : Fin N → ℂ} (kStar : Fin N → Fin K) (hkStar : IsOptimalPhaseConfig K h₀ h kStar)
    (hg : receivedGain h₀ h (configPhases K kStar) ≠ 0) :
    ∃ r ≤ (sortedLambdas K (chanPhase h)).length - 1,
      receivedPower h₀ h
        (arcPhaseAt K hK (chanPhase h) (arcSampleAngle K (chanPhase h) (0 + (r : ℤ)))) =
        receivedPower h₀ h (configPhases K kStar) := by
  set α := chanPhase h; set L := (sortedLambdas K α).length
  by_cases hK2 : 2 ≤ K
  · have hLpos : 0 < L := sortedLambdas_length_pos hK hN α
    set ψ₀ := optUnitPhase (receivedGain h₀ h (configPhases K kStar))
    have hψ₀_Ico : ψ₀ ∈ Set.Ico 0 (2 * Real.pi) := by
      dsimp only [ψ₀]; rw [optUnitPhase_def]; exact realMod_mem_Ico Real.two_pi_pos _
    by_cases hle : ψ₀ ≤ cycLambda K α (0 + ((L - 1 : ℕ) : ℤ))
    · exact receivedPower_cover_of_window hK2 hN hkStar hg (optUnitDirCircle_eq_exp _ hg).symm
        (lt_of_lt_of_le (cycLambda_neg_one_lt_zero hK hN α) hψ₀_Ico.1) hle
    · push Not at hle
      have hψ_exp : Circle.exp (ψ₀ - 2 * Real.pi) =
          optUnitDirCircle (receivedGain h₀ h (configPhases K kStar)) hg := by
        rw [Circle.exp_sub, Circle.exp_two_pi, div_one]; exact (optUnitDirCircle_eq_exp _ hg).symm
      have hlo : cycLambda K α (0 - 1) < ψ₀ - 2 * Real.pi := by
        rw [show (0 : ℤ) + ((L - 1 : ℕ) : ℤ) = (-1 : ℤ) + (L : ℤ) by omega,
          cycLambda_add_L K α (-1) hLpos] at hle
        rw [zero_sub]; linarith
      have hhi : ψ₀ - 2 * Real.pi ≤ cycLambda K α (0 + ((L - 1 : ℕ) : ℤ)) := by
        have h0_le := (cycLambda_strictMono K α hLpos).monotone
          (show (0 : ℤ) ≤ 0 + ((L - 1 : ℕ) : ℤ) by omega)
        linarith [hψ₀_Ico.2, zero_le_cycLambda_zero hK hN α]
      exact receivedPower_cover_of_window hK2 hN hkStar hg hψ_exp hlo hhi
  · have hK1 : K = 1 := by omega
    subst hK1
    refine ⟨0, Nat.zero_le _, ?_⟩
    rw [show arcPhaseAt 1 hK α (arcSampleAngle 1 α (0 + (0 : ℕ))) = configPhases 1 kStar by
      ext n
      rw [arcPhaseAt_apply, configPhases_apply]
      exact congrArg _ (Subsingleton.elim _ _)]

private lemma cos_bound_of_optimal {N K : ℕ} (hK : 2 ≤ K) {h₀ : ℂ} (hh₀ : h₀ ≠ 0)
    {h : Fin N → ℂ} {kStar : Fin N → Fin K} (hk : IsOptimalPhaseConfig K h₀ h kStar)
    (α₀ : ℝ) (hh₀_polar : h₀ * unitPhasor (-α₀) = (‖h₀‖ : ℂ)) :
    let w := cascadedGain h (configPhases K kStar) * unitPhasor (-α₀)
    ‖w‖ * Real.cos (Real.pi / K) ≤ w.re := by
  intro w
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hKpos : 0 < K := by omega
    have hKreal : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
    have hK2r : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hω : 0 < phaseStep K := phaseStep_pos hKpos
    set β := w.arg; set m : ℤ := ⌊-β / phaseStep K + 1 / 2⌋
    have hdiv : (-β + phaseStep K / 2) / phaseStep K = -β / phaseStep K + 1 / 2 := by
      field_simp
    have hmul_lo : (m : ℝ) * phaseStep K ≤ -β + phaseStep K / 2 :=
      (le_div_iff₀ hω).mp (hdiv ▸ Int.floor_le _)
    have hmul_hi : -β + phaseStep K / 2 < ((m : ℝ) + 1) * phaseStep K :=
      (div_lt_iff₀ hω).mp (hdiv ▸ Int.lt_floor_add_one _)
    have hhalf : phaseStep K / 2 = Real.pi / K := by rw [phaseStep_def]; ring
    set δ := β + (m : ℝ) * phaseStep K
    have hδ_abs : |δ| ≤ Real.pi / K := abs_le.mpr ⟨by linarith, by linarith⟩
    have hpiK_lt : Real.pi / K < Real.pi := by
      rw [div_lt_iff₀ hKreal]; nlinarith [Real.pi_pos, hK2r]
    have hcos_le : Real.cos (Real.pi / K) ≤ Real.cos δ := by
      rw [← Real.cos_abs δ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg δ) hpiK_lt.le hδ_abs
    set k' : Fin N → Fin K := fun n ↦ ⟨((kStar n : ℤ) + m).natMod K, Int.natMod_lt hKpos.ne'⟩
    have hrot : cascadedGain h (configPhases K k') =
        unitPhasor ((m : ℝ) * phaseStep K) * cascadedGain h (configPhases K kStar) := by
      rw [cascadedGain_def, cascadedGain_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hph : unitPhasor (configPhases K k' n) =
          unitPhasor ((m : ℝ) * phaseStep K) * unitPhasor (configPhases K kStar n) := by
        rw [configPhases_apply, ← unitPhasor_mul_phaseStep_int K ((kStar n : ℤ) + m) hKpos,
          Int.cast_add, Int.cast_natCast, add_mul, unitPhasor_add, ← discretePhase_def,
          ← configPhases_apply]
        ring
      rw [hph, mul_left_comm]
    set w' := unitPhasor ((m : ℝ) * phaseStep K) * w
    have hv'_eq : receivedGain h₀ h (configPhases K k') * unitPhasor (-α₀) =
        (‖h₀‖ : ℂ) + w' := by
      rw [receivedGain_def, add_mul, hh₀_polar, hrot]; simp only [w', w]; ring
    have hnorm_sq : ∀ z : ℂ, ‖z‖ = ‖w‖ → ‖(‖h₀‖ : ℂ) + z‖ ^ 2 =
        ‖h₀‖ ^ 2 + 2 * ‖h₀‖ * z.re + ‖w‖ ^ 2 := fun z hz ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_add]
      have hsq : z.re * z.re + z.im * z.im = ‖w‖ ^ 2 := by
        rw [← hz, Complex.sq_norm, Complex.normSq_apply]
      linarith
    have hpow_le : ‖(‖h₀‖ : ℂ) + w'‖ ^ 2 ≤ ‖(‖h₀‖ : ℂ) + w‖ ^ 2 := by
      have hk' := (isOptimalPhaseConfig_def ..).mp hk k'
      rw [receivedPower_def, receivedPower_def] at hk'
      rw [← hv'_eq, ← show receivedGain h₀ h (configPhases K kStar) * unitPhasor (-α₀) =
        (‖h₀‖ : ℂ) + w from by rw [receivedGain_def, add_mul, hh₀_polar],
        norm_mul, norm_unitPhasor, mul_one, norm_mul, norm_unitPhasor, mul_one]
      exact hk'
    have hw'_re_le : w'.re ≤ w.re := by
      rw [hnorm_sq w' (by simp [w', norm_unitPhasor]), hnorm_sq w rfl] at hpow_le
      have hh₀_pos : 0 < ‖h₀‖ := norm_pos_iff.mpr hh₀
      nlinarith
    have hw'_re_eq : w'.re = ‖w‖ * Real.cos δ := by
      have hw_polar : w = (‖w‖ : ℂ) * unitPhasor β := by
        rw [unitPhasor_def]; exact (Complex.norm_mul_exp_arg_mul_I w).symm
      have hprod : w' = (‖w‖ : ℂ) * unitPhasor δ := by
        conv_lhs => rw [show w' = unitPhasor ((m : ℝ) * phaseStep K) * w from rfl, hw_polar]
        rw [show δ = β + (m : ℝ) * phaseStep K from rfl, unitPhasor_add]; ring
      rw [hprod, unitPhasor_def, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    exact le_trans (mul_le_mul_of_nonneg_left hcos_le (norm_nonneg w)) (hw'_re_eq ▸ hw'_re_le)

/-- Core optimality cone lemma (`h₀ ≠ 0`, `K ≥ 2`): at any optimal discrete phase configuration
`kStar`, the optimal received channel gain `g*` is nonzero and its unit direction lies strictly
inside the open cone `(α₀ - π/K, α₀ + π/K)`. -/
theorem exists_angle_optUnitDir_mem_Ioo {N K : ℕ} (hK : 2 ≤ K) {h₀ : ℂ} (hh₀ : h₀ ≠ 0)
    {h : Fin N → ℂ} {kStar : Fin N → Fin K} (hk : IsOptimalPhaseConfig K h₀ h kStar) :
    ∃ (hg : receivedGain h₀ h (configPhases K kStar) ≠ 0) (ψ : ℝ),
      ψ ∈ Set.Ioo (realMod (2 * Real.pi) (Complex.arg h₀) - Real.pi / K)
          (realMod (2 * Real.pi) (Complex.arg h₀) + Real.pi / K) ∧
        Circle.exp ψ = optUnitDirCircle (receivedGain h₀ h (configPhases K kStar)) hg := by
  have hKreal : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  set α₀ := realMod (2 * Real.pi) (Complex.arg h₀)
  set w := cascadedGain h (configPhases K kStar) * unitPhasor (-α₀)
  set v := receivedGain h₀ h (configPhases K kStar) * unitPhasor (-α₀)
  have hh₀_polar : h₀ * unitPhasor (-α₀) = (‖h₀‖ : ℂ) := by
    have h1 : h₀ = (‖h₀‖ : ℂ) * unitPhasor α₀ := by
      rw [show α₀ = realMod (2 * Real.pi) (Complex.arg h₀) from rfl,
        unitPhasor_realMod_two_pi, unitPhasor_def]
      exact (Complex.norm_mul_exp_arg_mul_I h₀).symm
    conv_lhs => arg 1; rw [h1]
    rw [mul_assoc, ← unitPhasor_add, add_neg_cancel, unitPhasor_zero, mul_one]
  have hv_eq : v = (‖h₀‖ : ℂ) + w := by simp only [v, w, receivedGain_def, add_mul, hh₀_polar]
  have hw_re_bound := cos_bound_of_optimal hK hh₀ hk α₀ hh₀_polar
  have hpiK_pos : 0 < Real.pi / K := div_pos Real.pi_pos hKreal
  have hpiK_le : Real.pi / K ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hK2
  have hcos_nn : 0 ≤ Real.cos (Real.pi / K) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hpiK_le⟩
  have hsin_pos : 0 < Real.sin (Real.pi / K) :=
    Real.sin_pos_of_pos_of_lt_pi hpiK_pos (lt_of_le_of_lt hpiK_le (by linarith [Real.pi_pos]))
  have hv_re_pos : 0 < v.re := by
    rw [hv_eq, Complex.add_re, Complex.ofReal_re]
    linarith [norm_pos_iff.mpr hh₀, mul_nonneg (norm_nonneg w) hcos_nn]
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hv_re_pos; exact lt_irrefl 0 hv_re_pos
  have hg_ne : receivedGain h₀ h (configPhases K kStar) ≠ 0 := fun hg0 ↦ hv_ne (by simp [v, hg0])
  have hv_im_bound : |v.im| ≤ ‖w‖ * Real.sin (Real.pi / K) := by
    have him : v.im = w.im := by rw [hv_eq, Complex.add_im, Complex.ofReal_im, zero_add]
    have hsq : v.im ^ 2 ≤ (‖w‖ * Real.sin (Real.pi / K)) ^ 2 := by
      have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hcos_sq : (‖w‖ * Real.cos (Real.pi / K)) ^ 2 ≤ w.re ^ 2 :=
        sq_le_sq' (by linarith [mul_nonneg (norm_nonneg w) hcos_nn]) hw_re_bound
      rw [him]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi / K)]
    rw [← abs_of_nonneg (mul_nonneg (norm_nonneg w) hsin_pos.le)]
    exact sq_le_sq.mp hsq
  have hcross : |v.im| * Real.cos (Real.pi / K) < v.re * Real.sin (Real.pi / K) := by
    have h1 := mul_le_mul_of_nonneg_right hv_im_bound hcos_nn
    have h2 := mul_le_mul_of_nonneg_right hw_re_bound hsin_pos.le
    have h3 : w.re * Real.sin (Real.pi / K) < v.re * Real.sin (Real.pi / K) := by
      rw [hv_eq, Complex.add_re, Complex.ofReal_re]
      exact mul_lt_mul_of_pos_right (lt_add_of_pos_left _ (norm_pos_iff.mpr hh₀)) hsin_pos
    linarith
  have hv_arg_lt_pi2 : |v.arg| < Real.pi / 2 := by
    have hcos_pos : 0 < Real.cos |v.arg| := by
      rw [Real.cos_abs, Complex.cos_arg hv_ne]; exact div_pos hv_re_pos (norm_pos_iff.mpr hv_ne)
    by_contra hge; push Not at hge
    have hle_pi : |v.arg| ≤ Real.pi :=
      abs_le.mpr ⟨(Complex.neg_pi_lt_arg v).le, Complex.arg_le_pi v⟩
    have hcos_nonpos : Real.cos |v.arg| ≤ 0 := by
      rw [← Real.cos_pi_div_two]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hle_pi hge
    linarith
  have hv_arg_lt : |v.arg| < Real.pi / K := by
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hsin_abs_le : Real.sin |v.arg| ≤ |v.im| / ‖v‖ := by
      rcases le_or_gt 0 v.arg with h | h
      · rw [abs_of_nonneg h, Complex.sin_arg]
        exact div_le_div_of_nonneg_right (le_abs_self _) hv_norm_pos.le
      · rw [abs_of_neg h, Real.sin_neg, Complex.sin_arg, ← neg_div]
        exact div_le_div_of_nonneg_right (neg_le_abs _) hv_norm_pos.le
    have hsin_diff_pos : 0 < Real.sin (Real.pi / K - |v.arg|) := by
      have hge :
          (v.re * Real.sin (Real.pi / K) - |v.im| * Real.cos (Real.pi / K)) / ‖v‖ ≤
            Real.sin (Real.pi / K - |v.arg|) := by
        rw [Real.sin_sub, Real.cos_abs, Complex.cos_arg hv_ne]
        have hmul := mul_le_mul_of_nonneg_left hsin_abs_le hcos_nn
        have halg :
            (v.re * Real.sin (Real.pi / K) - |v.im| * Real.cos (Real.pi / K)) / ‖v‖ =
              Real.sin (Real.pi / K) * (v.re / ‖v‖) -
                Real.cos (Real.pi / K) * (|v.im| / ‖v‖) := by ring
        linarith
      exact lt_of_lt_of_le (div_pos (sub_pos.mpr hcross) hv_norm_pos) hge
    by_contra hge; push Not at hge
    have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hge)
      (by linarith [hv_arg_lt_pi2])
    rw [show Real.pi / K - |v.arg| = -(|v.arg| - Real.pi / K) by ring,
      Real.sin_neg] at hsin_diff_pos
    linarith
  refine ⟨hg_ne, α₀ + v.arg, ?_, ?_⟩
  · have := abs_lt.mp hv_arg_lt; exact ⟨by linarith, by linarith⟩
  · ext
    rw [Circle.coe_exp, coe_optUnitDirCircle, optUnitDir_def, ← unitPhasor_def, unitPhasor_add]
    have hv_polar : v = (‖v‖ : ℂ) * unitPhasor v.arg := by
      rw [unitPhasor_def]; exact (Complex.norm_mul_exp_arg_mul_I v).symm
    have hg_eq : receivedGain h₀ h (configPhases K kStar) = v * unitPhasor α₀ := by
      simp only [v]; rw [mul_assoc, ← unitPhasor_add, neg_add_cancel, unitPhasor_zero, mul_one]
    have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv_ne)
    conv_rhs => rw [hg_eq, hv_polar]
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_unitPhasor]
    field_simp

/-! ### Algorithm 1 (`algorithm.tex` `alg:alg2`) -/

/-- Active element set $\mathcal{N}(\lambda_l)$ at step `l` of Algorithm 1. -/
def alg1ActiveSet {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (l : ℕ) : Finset (Fin N) :=
  if hl : l < (sortedLambdas K α).length then
    activeAtLambda K α ((sortedLambdas K α)[l]'hl)
  else ∅

theorem alg1ActiveSet_def {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (l : ℕ) :
    alg1ActiveSet K α l =
      if hl : l < (sortedLambdas K α).length then
        activeAtLambda K α ((sortedLambdas K α)[l]'hl)
      else ∅ := by unfold alg1ActiveSet; rfl

/-- Number of loop iterations $L - 1$ in Algorithm 1. -/
def alg1StepCount {N : ℕ} (K : ℕ) (α : Fin N → ℝ) : ℕ :=
  (sortedLambdas K α).length - 1

theorem alg1StepCount_def {N : ℕ} (K : ℕ) (α : Fin N → ℝ) :
    alg1StepCount K α = (sortedLambdas K α).length - 1 := by unfold alg1StepCount; rfl

/-- Initial discrete phase configuration of Algorithm 1 at $\angle\mu = 0$. -/
def alg1InitConfig {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) : Fin N → Fin K :=
  fun n ↦ leftPhaseIdx K hK (α n) 0

theorem alg1InitConfig_def {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) :
    alg1InitConfig hK α = fun n ↦ leftPhaseIdx K hK (α n) 0 := by unfold alg1InitConfig; rfl

/-- Discrete phase configuration output by Algorithm 1. -/
def alg1Config {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) : Fin N → Fin K :=
  let α := chanPhase h
  (algRunState hK h₀ h (alg1ActiveSet K α) (alg1InitConfig hK α) (alg1StepCount K α)).kBest

theorem alg1Config_def {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) :
    alg1Config hK h₀ h =
      let α := chanPhase h
      (algRunState hK h₀ h (alg1ActiveSet K α) (alg1InitConfig hK α)
        (alg1StepCount K α)).kBest := by
  unfold alg1Config; rfl

/-- Global optimality of Algorithm 1 for all $K > 0$, $N \ge 0$, $h_0 \in \mathbb{C}$, and $h$. -/
theorem alg1Config_optimal {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) :
    IsOptimalPhaseConfig K h₀ h (alg1Config hK h₀ h) := by
  by_cases hN : N = 0
  · subst hN; rw [isOptimalPhaseConfig_def]; intro k'
    rw [show k' = alg1Config hK h₀ h by ext n; exact Fin.elim0 n]
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  set α := chanPhase h
  have hLpos : 0 < (sortedLambdas K α).length := sortedLambdas_length_pos hK hNpos α
  have hS : ∀ r < alg1StepCount K α,
      alg1ActiveSet K α r = activeAtLambda K α (cycLambda K α (0 + (r : ℤ))) := by
    intro r hr; rw [alg1StepCount_def] at hr
    have hrL : r < (sortedLambdas K α).length := by omega
    rw [alg1ActiveSet_def, dite_eq_left hrL, zero_add, cycLambda_nat K α hrL]
  have hwalk := algRunState_arcWalk hK hNpos h₀ h α (alg1ActiveSet K α) 0 0
    (alg1StepCount K α) (cycLambda_neg_one_lt_zero hK hNpos α)
    (zero_le_cycLambda_zero hK hNpos α) hS
  have hbest : ∀ r ≤ alg1StepCount K α,
      receivedPower h₀ h (arcPhaseAt K hK α (arcSampleAngle K α (0 + (r : ℤ)))) ≤
        receivedPower h₀ h (configPhases K (alg1Config hK h₀ h)) := by
    intro r hr; rw [alg1Config_def, ← (hwalk r hr).2]
    exact algRunState_receivedPower_le_best hK h₀ h (alg1ActiveSet K α) (alg1InitConfig hK α) hr
  exact receivedPower_best_ge_of_forall_arc hK hNpos hbest fun kStar hkStar hg ↦
    alg1StepCount_def K α ▸ receivedPower_cover_alg1 hK hNpos kStar hkStar hg

/-! ### Algorithm 3 (`fewerthanNsteps.tex` `alg:alg32`, `appendixb.tex`) -/

/-- Initial angle $\angle\mu_0$ for Algorithms 2 and 3: $0$ when $h_0 = 0$, and
$(\arg h_0 \bmod 2\pi) - \pi/K$ when $h_0 \ne 0$. -/
def alg3InitAngle (h₀ : ℂ) (K : ℕ) : ℝ :=
  if h₀ = 0 then 0 else realMod (2 * Real.pi) (Complex.arg h₀) - Real.pi / K

theorem alg3InitAngle_def (h₀ : ℂ) (K : ℕ) :
    alg3InitAngle h₀ K =
      if h₀ = 0 then 0 else realMod (2 * Real.pi) (Complex.arg h₀) - Real.pi / K := by
  unfold alg3InitAngle; rfl

@[simp] lemma alg3InitAngle_zero (K : ℕ) : alg3InitAngle 0 K = 0 := by
  rw [alg3InitAngle_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

lemma alg3InitAngle_ne_zero {h₀ : ℂ} (hh₀ : h₀ ≠ 0) (K : ℕ) :
    alg3InitAngle h₀ K = realMod (2 * Real.pi) (Complex.arg h₀) - Real.pi / K := by
  rw [alg3InitAngle_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hh₀)]

/-- Active element set $\mathcal{R}_{m_r}$ at step `r` of Algorithm 3. -/
def alg3ActiveSet {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (ϕ₀ : ℝ) (r : ℕ) : Finset (Fin N) :=
  if hr : r < (sortedUpdateOffsets K α ϕ₀).length then
    @Finset.filter (Fin N)
      (fun n ↦ updateOffset K ϕ₀ (α n) = (sortedUpdateOffsets K α ϕ₀)[r]'hr)
      (Classical.decPred _) Finset.univ
  else ∅

theorem alg3ActiveSet_def {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (ϕ₀ : ℝ) (r : ℕ) :
    alg3ActiveSet K α ϕ₀ r =
      if hr : r < (sortedUpdateOffsets K α ϕ₀).length then
        @Finset.filter (Fin N)
          (fun n ↦ updateOffset K ϕ₀ (α n) = (sortedUpdateOffsets K α ϕ₀)[r]'hr)
          (Classical.decPred _) Finset.univ
      else ∅ := by unfold alg3ActiveSet; rfl

/-- Step count of Algorithm 3: $D - 1$ when $h_0 = 0$, and $D$ when $h_0 \ne 0$. -/
def alg3StepCount {N : ℕ} (K : ℕ) (h₀ : ℂ) (h : Fin N → ℂ) : ℕ :=
  if h₀ = 0 then (sortedGammas K (chanPhase h)).length - 1
  else (sortedGammas K (chanPhase h)).length

theorem alg3StepCount_def {N : ℕ} (K : ℕ) (h₀ : ℂ) (h : Fin N → ℂ) :
    alg3StepCount K h₀ h =
      if h₀ = 0 then (sortedGammas K (chanPhase h)).length - 1
      else (sortedGammas K (chanPhase h)).length := by unfold alg3StepCount; rfl

/-- Initial discrete phase configuration of Algorithm 3 at `alg3InitAngle h₀ K`. -/
def alg3InitConfig {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) : Fin N → Fin K :=
  fun n ↦ leftPhaseIdx K hK (chanPhase h n) (alg3InitAngle h₀ K)

theorem alg3InitConfig_def {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) :
    alg3InitConfig hK h₀ h = fun n ↦ leftPhaseIdx K hK (chanPhase h n) (alg3InitAngle h₀ K) := by
  unfold alg3InitConfig; rfl

/-- Discrete phase configuration output by Algorithm 3 (with $D - 1$ steps when $h_0 = 0$ and
$D$ steps when $h_0 \ne 0$). -/
def alg3Config {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) : Fin N → Fin K :=
  let α := chanPhase h; let ϕ₀ := alg3InitAngle h₀ K
  (algRunState hK h₀ h (alg3ActiveSet K α ϕ₀) (alg3InitConfig hK h₀ h)
    (alg3StepCount K h₀ h)).kBest

theorem alg3Config_def {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) :
    alg3Config hK h₀ h =
      let α := chanPhase h; let ϕ₀ := alg3InitAngle h₀ K
      (algRunState hK h₀ h (alg3ActiveSet K α ϕ₀) (alg3InitConfig hK h₀ h)
        (alg3StepCount K h₀ h)).kBest := by unfold alg3Config; rfl

/-- Full $D$-step variant of Algorithm 3 without the $h_0 = 0$ step truncation. -/
def alg3ConfigFull {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) : Fin N → Fin K :=
  let α := chanPhase h; let ϕ₀ := alg3InitAngle h₀ K
  (algRunState hK h₀ h (alg3ActiveSet K α ϕ₀) (alg3InitConfig hK h₀ h)
    (sortedGammas K α).length).kBest

theorem alg3ConfigFull_def {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) :
    alg3ConfigFull hK h₀ h =
      let α := chanPhase h; let ϕ₀ := alg3InitAngle h₀ K
      (algRunState hK h₀ h (alg3ActiveSet K α ϕ₀) (alg3InitConfig hK h₀ h)
        (sortedGammas K α).length).kBest := by unfold alg3ConfigFull; rfl

private lemma alg3ActiveSet_eq_activeAtLambda {N K : ℕ} (hK : 0 < K) (hN : 0 < N)
    (α : Fin N → ℝ) (ϕ₀ : ℝ) {i₀ : ℤ}
    (hi₀1 : cycLambda K α (i₀ - 1) < ϕ₀) (hi₀2 : ϕ₀ ≤ cycLambda K α i₀)
    {r : ℕ} (hr : r < (sortedGammas K α).length) :
    alg3ActiveSet K α ϕ₀ r = activeAtLambda K α (cycLambda K α (i₀ + (r : ℤ))) := by
  have hr' : r < (sortedUpdateOffsets K α ϕ₀).length :=
    Nat.lt_of_lt_of_eq hr (sortedUpdateOffsets_length hK α ϕ₀).symm
  have hmem_sort : (sortedUpdateOffsets K α ϕ₀)[r]'hr' ∈
      (reducedClasses K α).image (updateOffset K ϕ₀) := by
    rw [← Finset.mem_sort (· ≤ ·), ← sortedUpdateOffsets_def]; exact List.getElem_mem hr'
  obtain ⟨γ, hγ, hγ_eq⟩ := Finset.mem_image.mp hmem_sort
  have hact := (((appendixb_order_eq hK hN α ϕ₀).2.2 i₀ hi₀1 hi₀2 ⟨r, hr⟩).2 γ hγ).mp hγ_eq
  change activeAtLambda K α (cycLambda K α (i₀ + (r : ℤ))) = equivClassR K α γ at hact
  rw [hact, alg3ActiveSet_def, dite_eq_left hr']
  ext n
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_equivClassR]
  rw [← hγ_eq, ← updateOffset_reducedPhase hK ϕ₀ (α n)]
  have hred : reducedPhase K (α n) ∈ reducedClasses K α := by
    rw [reducedClasses_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ n)
  exact ⟨fun heq ↦ updateOffset_injOn_reducedClasses hK α ϕ₀ hred hγ heq, fun heq ↦ by rw [heq]⟩

private lemma alg3_run_optimal {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) (steps : ℕ)
    (hsteps_le : steps ≤ (sortedGammas K (chanPhase h)).length)
    (hsteps_ge : if h₀ = 0 then (sortedGammas K (chanPhase h)).length - 1 ≤ steps
      else steps = (sortedGammas K (chanPhase h)).length) :
    IsOptimalPhaseConfig K h₀ h
      (algRunState hK h₀ h (alg3ActiveSet K (chanPhase h) (alg3InitAngle h₀ K))
        (alg3InitConfig hK h₀ h) steps).kBest := by
  by_cases hN : N = 0
  · subst hN; rw [isOptimalPhaseConfig_def]; intro k'
    rw [show k' = _ by ext n; exact Fin.elim0 n]
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  set α := chanPhase h; set ϕ₀ := alg3InitAngle h₀ K
  obtain ⟨i₀, ⟨hi₀1, hi₀2⟩, _⟩ := exists_cycLambda_window hK hNpos α ϕ₀
  have hS : ∀ r < steps,
      alg3ActiveSet K α ϕ₀ r = activeAtLambda K α (cycLambda K α (i₀ + (r : ℤ))) :=
    fun r hr ↦ alg3ActiveSet_eq_activeAtLambda hK hNpos α ϕ₀ hi₀1 hi₀2 (lt_of_lt_of_le hr hsteps_le)
  have hwalk := algRunState_arcWalk hK hNpos h₀ h α (alg3ActiveSet K α ϕ₀) i₀ ϕ₀ steps
    hi₀1 hi₀2 hS
  have hbest : ∀ r ≤ steps,
      receivedPower h₀ h (arcPhaseAt K hK α (arcSampleAngle K α (i₀ + (r : ℤ)))) ≤
        receivedPower h₀ h (configPhases K (algRunState hK h₀ h (alg3ActiveSet K α ϕ₀)
          (alg3InitConfig hK h₀ h) steps).kBest) := by
    intro r hr; rw [← (hwalk r hr).2]
    exact algRunState_receivedPower_le_best hK h₀ h (alg3ActiveSet K α ϕ₀)
      (alg3InitConfig hK h₀ h) hr
  refine receivedPower_best_ge_of_forall_arc hK hNpos hbest fun kStar hkStar hg ↦ ?_
  by_cases hK2 : 2 ≤ K
  · by_cases hh₀ : h₀ = 0
    · subst hh₀; simp only [↓reduceIte] at hsteps_ge
      exact receivedPower_cover_of_period_D_zero hK2 hNpos hkStar hg hsteps_ge
    · simp only [hh₀, ↓reduceIte] at hsteps_ge
      obtain ⟨_, ψ, hψ_Ioo, hψ_exp⟩ := exists_angle_optUnitDir_mem_Ioo hK2 hh₀ hkStar
      have hϕ₀_eq := alg3InitAngle_ne_zero hh₀ K
      have hϕ₀_add : ϕ₀ + phaseStep K = realMod (2 * Real.pi) (Complex.arg h₀) + Real.pi / K := by
        dsimp only [ϕ₀]; rw [hϕ₀_eq, phaseStep_def]; ring
      have hψ_lo : cycLambda K α (i₀ - 1) < ψ := by linarith [hψ_Ioo.1, hϕ₀_eq]
      have hψ_hi : ψ ≤ cycLambda K α (i₀ + (steps : ℤ)) := by
        rw [hsteps_ge, cycLambda_add_period_D hK hNpos α i₀]; linarith [hψ_Ioo.2, hϕ₀_add]
      exact receivedPower_cover_of_window hK2 hNpos hkStar hg hψ_exp hψ_lo hψ_hi
  · have hK1 : K = 1 := by omega
    subst hK1; refine ⟨0, Nat.zero_le _, ?_⟩
    rw [show arcPhaseAt 1 hK α (arcSampleAngle 1 α (i₀ + (0 : ℕ))) = configPhases 1 kStar by
      ext n
      rw [arcPhaseAt_apply, configPhases_apply]
      exact congrArg _ (Subsingleton.elim _ _)]

/-- Global optimality of Algorithm 3 (with $D - 1$ steps when $h_0 = 0$ and $D$ steps when
$h_0 \ne 0$). -/
theorem alg3Config_optimal {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) :
    IsOptimalPhaseConfig K h₀ h (alg3Config hK h₀ h) := by
  rw [alg3Config_def]
  refine alg3_run_optimal hK h₀ h (alg3StepCount K h₀ h) ?_ ?_
  · rw [alg3StepCount_def]; split_ifs <;> omega
  · rw [alg3StepCount_def]; split_ifs <;> simp

/-- Global optimality of the full $D$-step Algorithm 3. -/
theorem alg3ConfigFull_optimal {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) :
    IsOptimalPhaseConfig K h₀ h (alg3ConfigFull hK h₀ h) := by
  rw [alg3ConfigFull_def]
  exact alg3_run_optimal hK h₀ h (sortedGammas K (chanPhase h)).length le_rfl
    (by split_ifs <;> simp)

/-! ### Algorithm 2 (`Nsteps.tex` `alg:alg31`) -/

/-- Sorted list of RIS indices in ascending order of `updateOffset K ϕ₀ (α n)`. -/
def alg2OrderList {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (ϕ₀ : ℝ) : List (Fin N) :=
  (List.finRange N).mergeSort fun a b ↦
    @decide (updateOffset K ϕ₀ (α a) ≤ updateOffset K ϕ₀ (α b)) (Classical.propDecidable _)

theorem alg2OrderList_def {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (ϕ₀ : ℝ) :
    alg2OrderList K α ϕ₀ = (List.finRange N).mergeSort fun a b ↦
      @decide (updateOffset K ϕ₀ (α a) ≤ updateOffset K ϕ₀ (α b)) (Classical.propDecidable _) := by
  unfold alg2OrderList; rfl

lemma alg2OrderList_length {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (ϕ₀ : ℝ) :
    (alg2OrderList K α ϕ₀).length = N := by
  rw [alg2OrderList_def, (List.mergeSort_perm _ _).length_eq, List.length_finRange]

/-- Elementwise permutation `n_0, n_1, ..., n_{N-1}` sorting `updateOffset K ϕ₀ (α n)`. -/
def alg2Order {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (ϕ₀ : ℝ) (r : Fin N) : Fin N :=
  (alg2OrderList K α ϕ₀)[r.1]'(by rw [alg2OrderList_length]; exact r.isLt)

theorem alg2Order_def {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (ϕ₀ : ℝ) (r : Fin N) :
    alg2Order K α ϕ₀ r =
      (alg2OrderList K α ϕ₀)[r.1]'(by rw [alg2OrderList_length]; exact r.isLt) := by
  unfold alg2Order; rfl

lemma alg2Order_bijective {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (ϕ₀ : ℝ) :
    Function.Bijective (alg2Order K α ϕ₀) := by
  have hnodup : (alg2OrderList K α ϕ₀).Nodup := by
    rw [alg2OrderList_def]
    exact (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_finRange N)
  have hinj : Function.Injective (alg2Order K α ϕ₀) := fun r₁ r₂ h ↦ by
    rw [alg2Order_def, alg2Order_def] at h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h)
  exact (Fintype.bijective_iff_injective_and_card (alg2Order K α ϕ₀)).mpr ⟨hinj, rfl⟩

/-- Singleton active element set `{alg2Order K α ϕ₀ r}` at step `r` of Algorithm 2. -/
def alg2ActiveSet {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (ϕ₀ : ℝ) (r : ℕ) : Finset (Fin N) :=
  if hr : r < N then {alg2Order K α ϕ₀ ⟨r, hr⟩} else ∅

theorem alg2ActiveSet_def {N : ℕ} (K : ℕ) (α : Fin N → ℝ) (ϕ₀ : ℝ) (r : ℕ) :
    alg2ActiveSet K α ϕ₀ r = if hr : r < N then {alg2Order K α ϕ₀ ⟨r, hr⟩} else ∅ := by
  unfold alg2ActiveSet; rfl

/-- Step count of Algorithm 2: $N - 1$ when $h_0 = 0$, and $N$ when $h_0 \ne 0$. -/
def alg2StepCount (N : ℕ) (h₀ : ℂ) : ℕ :=
  if h₀ = 0 then N - 1 else N

theorem alg2StepCount_def (N : ℕ) (h₀ : ℂ) :
    alg2StepCount N h₀ = if h₀ = 0 then N - 1 else N := by unfold alg2StepCount; rfl

/-- Sequence of $N + 1$ candidate phase configurations traversed by Algorithm 2 (reusable for the
multicast extension). -/
def alg2Candidates {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) :
    Fin (N + 1) → Fin N → Fin K :=
  let α := chanPhase h; let ϕ₀ := alg3InitAngle h₀ K
  fun j ↦ (algRunState hK h₀ h (alg2ActiveSet K α ϕ₀)
    (fun n ↦ leftPhaseIdx K hK (α n) ϕ₀) j.1).kCur

theorem alg2Candidates_def {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) :
    alg2Candidates hK h₀ h =
      let α := chanPhase h; let ϕ₀ := alg3InitAngle h₀ K
      fun j ↦ (algRunState hK h₀ h (alg2ActiveSet K α ϕ₀)
        (fun n ↦ leftPhaseIdx K hK (α n) ϕ₀) j.1).kCur := by unfold alg2Candidates; rfl

@[simp] lemma alg2Candidates_apply {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (j : Fin (N + 1)) :
    alg2Candidates hK h₀ h j =
      (algRunState hK h₀ h (alg2ActiveSet K (chanPhase h) (alg3InitAngle h₀ K))
        (fun n ↦ leftPhaseIdx K hK (chanPhase h n) (alg3InitAngle h₀ K)) j.1).kCur := by
  rw [alg2Candidates_def]

/-- Discrete phase configuration output by Algorithm 2. -/
def alg2Config {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) : Fin N → Fin K :=
  let α := chanPhase h; let ϕ₀ := alg3InitAngle h₀ K
  (algRunState hK h₀ h (alg2ActiveSet K α ϕ₀)
    (fun n ↦ leftPhaseIdx K hK (α n) ϕ₀) (alg2StepCount N h₀)).kBest

theorem alg2Config_def {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) :
    alg2Config hK h₀ h =
      let α := chanPhase h; let ϕ₀ := alg3InitAngle h₀ K
      (algRunState hK h₀ h (alg2ActiveSet K α ϕ₀)
        (fun n ↦ leftPhaseIdx K hK (α n) ϕ₀) (alg2StepCount N h₀)).kBest := by
  unfold alg2Config; rfl

private lemma updateOffset_inj_of_distinct {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) (ϕ₀ : ℝ)
    (hdist : ∀ n₁ n₂ : Fin N, n₁ ≠ n₂ → reducedPhase K (α n₁) ≠ reducedPhase K (α n₂)) :
    Function.Injective (fun n ↦ updateOffset K ϕ₀ (α n)) := by
  intro n₁ n₂ heq; dsimp only at heq; by_contra hne
  have h1 : reducedPhase K (α n₁) ∈ reducedClasses K α := by
    rw [reducedClasses_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ n₁)
  have h2 : reducedPhase K (α n₂) ∈ reducedClasses K α := by
    rw [reducedClasses_def]; exact Finset.mem_image_of_mem _ (Finset.mem_univ n₂)
  have heq' : updateOffset K ϕ₀ (reducedPhase K (α n₁)) =
      updateOffset K ϕ₀ (reducedPhase K (α n₂)) := by
    rw [updateOffset_reducedPhase hK ϕ₀ (α n₁), updateOffset_reducedPhase hK ϕ₀ (α n₂), heq]
  exact hdist n₁ n₂ hne (updateOffset_injOn_reducedClasses hK α ϕ₀ h1 h2 heq')

private lemma alg2ActiveSet_eq_alg3ActiveSet {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ) (ϕ₀ : ℝ)
    (hdist : ∀ n₁ n₂ : Fin N, n₁ ≠ n₂ → reducedPhase K (α n₁) ≠ reducedPhase K (α n₂))
    (r : ℕ) :
    alg2ActiveSet K α ϕ₀ r = alg3ActiveSet K α ϕ₀ r := by
  have hinj := updateOffset_inj_of_distinct hK α ϕ₀ hdist
  have hlen : (sortedUpdateOffsets K α ϕ₀).length = N := by
    rw [sortedUpdateOffsets_length hK α ϕ₀, sortedGammas_length_distinct K α hdist]
  by_cases hr : r < N
  · have hpair : (alg2OrderList K α ϕ₀).Pairwise
        (fun a b ↦ @decide (updateOffset K ϕ₀ (α a) ≤ updateOffset K ϕ₀ (α b))
          (Classical.propDecidable _) = true) := by
      rw [alg2OrderList_def]
      refine List.pairwise_mergeSort (fun a b c hab hbc ↦ ?_) (fun a b ↦ ?_) (List.finRange N)
      · simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc
      · rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        exact le_total _ _
    have hL1_pair : (List.ofFn (fun i : Fin N ↦
        updateOffset K ϕ₀ (α (alg2Order K α ϕ₀ i)))).Pairwise (· < ·) := by
      rw [List.pairwise_ofFn]
      intro i j hij
      have hrel := List.pairwise_iff_getElem.mp hpair i.1 j.1
        (by rw [alg2OrderList_length]; exact i.isLt) (by rw [alg2OrderList_length]; exact j.isLt)
        (Fin.mk_lt_mk.mp hij)
      simp only [decide_eq_true_eq, ← alg2Order_def] at hrel
      refine lt_of_le_of_ne hrel fun heq ↦ Fin.ne_of_lt hij ((alg2Order_bijective K α ϕ₀).injective
        (hinj heq))
    have hL2_pair : (sortedUpdateOffsets K α ϕ₀).Pairwise (· < ·) := by
      rw [sortedUpdateOffsets_def]; exact (Finset.sortedLT_sort _).pairwise
    have hsub : (List.ofFn (fun i : Fin N ↦
        updateOffset K ϕ₀ (α (alg2Order K α ϕ₀ i)))).toFinset ⊆
        (sortedUpdateOffsets K α ϕ₀).toFinset := by
      intro x hx; rw [List.mem_toFinset, List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
      rw [List.mem_toFinset, sortedUpdateOffsets_def, Finset.mem_sort,
        sortedUpdateOffsets_eq_image_univ hK α ϕ₀]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hL_eq : List.ofFn (fun i : Fin N ↦ updateOffset K ϕ₀ (α (alg2Order K α ϕ₀ i))) =
        sortedUpdateOffsets K α ϕ₀ :=
      pairwise_lt_eq_of_subset hL1_pair hL2_pair hsub (by simp [hlen])
    have hr' : r < (sortedUpdateOffsets K α ϕ₀).length := Nat.lt_of_lt_of_eq hr hlen.symm
    have hget : updateOffset K ϕ₀ (α (alg2Order K α ϕ₀ ⟨r, hr⟩)) =
        (sortedUpdateOffsets K α ϕ₀)[r]'hr' := by
      have hcon := congrArg (fun lst : List ℝ ↦ lst[r]?) hL_eq
      rw [List.getElem?_eq_getElem (by simp [hr]), List.getElem?_eq_getElem hr',
        Option.some.injEq, List.getElem_ofFn] at hcon
      exact hcon
    rw [alg2ActiveSet_def, dite_eq_left hr, alg3ActiveSet_def, dite_eq_left hr']
    ext n; simp only [Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, ← hget]
    exact ⟨fun heq ↦ by rw [heq], fun heq ↦ hinj heq⟩
  · have hr' : ¬ r < (sortedUpdateOffsets K α ϕ₀).length := by rwa [hlen]
    rw [alg2ActiveSet_def, dite_eq_right hr, alg3ActiveSet_def, dite_eq_right hr']

/-- Under distinct reduced phases, Algorithm 2 produces the exact same phase configuration as
Algorithm 3. -/
theorem alg2Config_eq_alg3Config_of_distinct {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (hdist : ∀ n₁ n₂ : Fin N, n₁ ≠ n₂ →
      reducedPhase K (chanPhase h n₁) ≠ reducedPhase K (chanPhase h n₂)) :
    alg2Config hK h₀ h = alg3Config hK h₀ h := by
  set α := chanPhase h; set ϕ₀ := alg3InitAngle h₀ K
  have hact : alg2ActiveSet K α ϕ₀ = alg3ActiveSet K α ϕ₀ :=
    funext (alg2ActiveSet_eq_alg3ActiveSet hK α ϕ₀ hdist)
  have hsteps : alg2StepCount N h₀ = alg3StepCount K h₀ h := by
    rw [alg2StepCount_def, alg3StepCount_def, sortedGammas_length_distinct K α hdist]
  rw [alg2Config_def, alg3Config_def]; dsimp only
  rw [← alg3InitConfig_def hK h₀ h, hact, hsteps]

/-- Global optimality of Algorithm 2 under distinct reduced phases (`Nsteps.tex`). -/
theorem alg2Config_optimal {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (hdist : ∀ n₁ n₂ : Fin N, n₁ ≠ n₂ →
      reducedPhase K (chanPhase h n₁) ≠ reducedPhase K (chanPhase h n₂)) :
    IsOptimalPhaseConfig K h₀ h (alg2Config hK h₀ h) := by
  rw [alg2Config_eq_alg3Config_of_distinct hK h₀ h hdist]; exact alg3Config_optimal hK h₀ h

/-- Global optimality of Algorithm 2 under $|\mathcal{N}(z)| \le 1$ for all $z \in \mathbb{S}^1$. -/
theorem alg2Config_optimal_of_card_le_one {N K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ)
    (hcard : ∀ z : Circle, (activeElements K (chanPhase h) z).card ≤ 1) :
    IsOptimalPhaseConfig K h₀ h (alg2Config hK h₀ h) :=
  alg2Config_optimal hK h₀ h ((activeElements_card_le_one_iff hK (chanPhase h)).mp hcard)

/-! ### No-Sort Boundary Evaluation Equivalence (`computationalcomplexity.tex:67`) -/

/-- At boundary point $s_{n'k'}$ (`k' : Fin K`), the left-limit selection on element $n'$ is
$((k' - 1) \bmod K)\,\omega$ (corresponding to $(k' - 1)\omega$ in 1-based indexing). -/
lemma arcPhaseAt_boundaryAngle_self {N K : ℕ} (hK : 0 < K) (α : Fin N → ℝ)
    (n' : Fin N) (k' : Fin K) :
    arcPhaseAt K hK α (boundaryAngle K (α n') (k' : ℤ)) n' =
      discretePhase K ⟨((k' : ℤ) - 1).natMod K, Int.natMod_lt hK.ne'⟩ := by
  have hω : 0 < phaseStep K := phaseStep_pos hK
  have h1 : boundaryAngle K (α n') ((k' : ℤ) - 1) < boundaryAngle K (α n') (k' : ℤ) := by
    rw [boundaryAngle_def, boundaryAngle_def]; push_cast; linarith
  have h2 : boundaryAngle K (α n') (k' : ℤ) ≤
      boundaryAngle K (α n') (((k' : ℤ) - 1) + 1) := by rw [sub_add_cancel]
  rw [arcPhaseAt_apply, leftPhaseIdx_def,
    leftStepIdx_eq_of_mem_Ioc hK (α n') ((k' : ℤ) - 1) h1 h2]

/-- Evaluating `arcPhaseAt` at all $NK$ boundary angles $s_{nk}$ produces the exact same set of
discrete phase configurations as evaluating `arcPhaseAt` on all $L$ sorted open arcs
(`computationalcomplexity.tex:67`). -/
theorem arcPhaseAt_boundaryAngle_range_eq {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (α : Fin N → ℝ) :
    Set.range (fun p : Fin N × Fin K ↦
        arcPhaseAt K hK α (boundaryAngle K (α p.1) (p.2 : ℤ))) =
      Set.range (fun l : Fin (sortedLambdas K α).length ↦
        arcPhaseAt K hK α (arcSampleAngle K α (l : ℤ))) := by
  set L := (sortedLambdas K α).length
  have hLpos : 0 < L := sortedLambdas_length_pos hK hN α
  have hmono := cycLambda_strictMono K α hLpos
  ext θ; simp only [Set.mem_range]; constructor
  · rintro ⟨⟨n, k⟩, rfl⟩
    obtain ⟨idx, hidx⟩ := boundaryAngle_mem_range_cycLambda hK α n (k : ℤ)
    set l : Fin L := ⟨idx.natMod L, Int.natMod_lt hLpos.ne'⟩; set q : ℤ := idx / (L : ℤ)
    have hidx_eq : idx = (l : ℤ) + q * (L : ℤ) := by
      have hmod : ((l : ℕ) : ℤ) = idx % (L : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg idx (Int.natCast_ne_zero.mpr hLpos.ne'))
      linarith [Int.ediv_mul_add_emod idx (L : ℤ)]
    have hsample : arcSampleAngle K α idx =
        arcSampleAngle K α (l : ℤ) + (q : ℝ) * (2 * Real.pi) := by
      rw [arcSampleAngle_def, arcSampleAngle_def, hidx_eq,
        show (l : ℤ) + q * (L : ℤ) - 1 = ((l : ℤ) - 1) + q * (L : ℤ) by ring,
        cycLambda_add_int_mul_L K α hLpos ((l : ℤ) - 1) q,
        cycLambda_add_int_mul_L K α hLpos (l : ℤ) q]
      ring
    have hexp : Circle.exp (arcSampleAngle K α idx) = Circle.exp (arcSampleAngle K α (l : ℤ)) := by
      rw [hsample, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
    refine ⟨l, ?_⟩
    rw [← hidx, arcPhaseAt_eq_arcSampleAngle hK α idx (hmono (by omega)) le_rfl,
      arcPhaseAt_eq_of_exp_eq hK α hexp]
  · rintro ⟨l, rfl⟩
    have hmem_lam : (sortedLambdas K α)[l.1] ∈ boundaryAnglesSet K α :=
      (mem_sortedLambdas K α).mp (List.getElem_mem l.isLt)
    rw [boundaryAnglesSet_def, Finset.mem_image] at hmem_lam
    obtain ⟨p, _, hp_eq⟩ := hmem_lam
    refine ⟨p, ?_⟩
    rw [← arcPhaseAt_eq_arcSampleAngle hK α (l : ℤ) (hmono (by omega)) le_rfl,
      cycLambda_nat K α l.isLt, ← hp_eq,
      arcPhaseAt_eq_of_exp_eq hK α (exp_realMod_two_pi _)]

/-- Maximizing received power over the $NK$ boundary angles $s_{nk}$ without sorting achieves the
global optimum of `(P1)`. -/
theorem noSort_boundary_sweep_optimal {N K : ℕ} (hK : 0 < K) (hN : 0 < N)
    {h₀ : ℂ} {h : Fin N → ℂ} {pStar : Fin N × Fin K}
    (hpStar : ∀ p : Fin N × Fin K,
      receivedPower h₀ h
        (arcPhaseAt K hK (chanPhase h) (boundaryAngle K (chanPhase h p.1) (p.2 : ℤ))) ≤
      receivedPower h₀ h
        (arcPhaseAt K hK (chanPhase h) (boundaryAngle K (chanPhase h pStar.1) (pStar.2 : ℤ)))) :
    IsOptimalPhaseConfig K h₀ h
      (fun n ↦ leftPhaseIdx K hK (chanPhase h n)
        (boundaryAngle K (chanPhase h pStar.1) (pStar.2 : ℤ))) := by
  set α := chanPhase h
  set kBest : Fin N → Fin K :=
    fun n ↦ leftPhaseIdx K hK (α n) (boundaryAngle K (α pStar.1) (pStar.2 : ℤ))
  have hconfig_eq : ∀ ψ : ℝ, configPhases K (fun n ↦ leftPhaseIdx K hK (α n) ψ) =
      arcPhaseAt K hK α ψ := fun ψ ↦ funext fun n ↦ by rw [configPhases_apply, arcPhaseAt_apply]
  have hbest_alg1 : ∀ r ≤ (sortedLambdas K α).length - 1,
      receivedPower h₀ h (arcPhaseAt K hK α (arcSampleAngle K α (0 + (r : ℤ)))) ≤
        receivedPower h₀ h (configPhases K kBest) := by
    intro r hr
    have hrL : r < (sortedLambdas K α).length := by
      have := sortedLambdas_length_pos hK hN α; omega
    have hmem : arcPhaseAt K hK α (arcSampleAngle K α (⟨r, hrL⟩ : Fin (sortedLambdas K α).length)) ∈
        Set.range (fun p : Fin N × Fin K ↦
          arcPhaseAt K hK α (boundaryAngle K (α p.1) (p.2 : ℤ))) := by
      rw [arcPhaseAt_boundaryAngle_range_eq hK hN α]; exact ⟨⟨r, hrL⟩, rfl⟩
    obtain ⟨p, hp_eq⟩ := hmem
    rw [zero_add, ← (show arcPhaseAt K hK α (boundaryAngle K (α p.1) (p.2 : ℤ)) =
      arcPhaseAt K hK α (arcSampleAngle K α (r : ℤ)) from hp_eq), hconfig_eq]
    exact hpStar p
  exact receivedPower_best_ge_of_forall_arc hK hN hbest_alg1 fun kStar hkStar hg ↦
    receivedPower_cover_alg1 hK hN kStar hkStar hg

/-- Existence of a boundary angle $s_{n'k'}$ whose left-limit discrete phase configuration solves
`(P1)` globally (`computationalcomplexity.tex:67`). -/
theorem exists_boundaryAngle_optimal {N K : ℕ} (hK : 0 < K) (hN : 0 < N)
    (h₀ : ℂ) (h : Fin N → ℂ) :
    ∃ p : Fin N × Fin K,
      IsOptimalPhaseConfig K h₀ h
        (fun n ↦ leftPhaseIdx K hK (chanPhase h n)
          (boundaryAngle K (chanPhase h p.1) (p.2 : ℤ))) := by
  have hne : (Finset.univ : Finset (Fin N × Fin K)).Nonempty :=
    ⟨(⟨0, hN⟩, ⟨0, hK⟩), Finset.mem_univ _⟩
  obtain ⟨pStar, _, hpStar⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N × Fin K))
    (fun p ↦ receivedPower h₀ h
      (arcPhaseAt K hK (chanPhase h) (boundaryAngle K (chanPhase h p.1) (p.2 : ℤ)))) hne
  exact ⟨pStar, noSort_boundary_sweep_optimal hK hN fun p ↦ hpStar p (Finset.mem_univ p)⟩

end Papers.arxiv_2311_07686
