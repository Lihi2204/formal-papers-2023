module

public import Papers.arxiv_2305_14816.Defs
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Lower Bounds and Concentration Separations for Offline Preference-Based RL

Formalization of `prop:tr`, `thm:lower`, and `thm:lower2` (`known.tex`, `proof_lower.tex`) for
`arXiv:2305.14816v2` (*Provable Offline Preference-Based Reinforcement Learning*, `CC0-1.0`).

- `IsOptPolicy`, `InThetaSt`, `InThetaStBar`, `InThetaTr`: optimality and policy/MDP classes
  `Θ_st(C)`, `Θ̄_st(C)`, and `Θ_tr(C)`.
- `prop_tr`, `prop_tr_fin`: exponential separation `C_st = C` versus `C_tr = C ^ H`.
- `klDiv_bernoulli_sigmoid_le`: quadratic upper bound `x ^ 2 / 2` on Bernoulli-sigmoid KL.
- `thm_lower`, `thm_lower_fin`: `v2` per-step reward minimax lower bound `(1 / 2) * min (C - 1) 1`
  on `Θ̄_st(C)` (`H ≥ 2`, `known.tex:188-196`, `proof_lower.tex:406-490`).
- `thm_lower2_unclipped_false`, `exists_lower_unclipped_disproof_witness`: disproof of unclipped
  `thm:lower2` (`known.tex:208-215`).
- `thm_lower2_repaired`: clipped minimax lower bound (`min 1 ...`) for `Θ_tr(C)`
  (`known.tex:208-215`, `proof_lower.tex:492-590`, noting `proof_lower.tex:588` prints
  `\Theta_{\mathrm{st}}(C)` for `\Theta_{\mathrm{tr}}(C)`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2305_14816

universe u v

/-! ### 1. Shared Lower-Bound Carriers and Predicates -/

section LowerBoundDefs

variable {S : Type u} {A : Type v}

/-- Policy optimality `π⋆ ∈ argmax_π J(π; r⋆, P⋆)` over history-dependent policies. -/
def IsOptPolicy [Fintype S] [Fintype A] (H : ℕ) (PStar : FhTransition S A)
    (rStar : Traj S A H → ℝ) (πStar : FhHistoryPolicy S A) : Prop :=
  ∀ π : FhHistoryPolicy S A, fhTrajValue H rStar PStar π ≤ fhTrajValue H rStar PStar πStar

/-- Characterization of `IsOptPolicy`. -/
@[simp] lemma isOptPolicy_iff [Fintype S] [Fintype A] (H : ℕ) (PStar : FhTransition S A)
    (rStar : Traj S A H → ℝ) (πStar : FhHistoryPolicy S A) :
    IsOptPolicy H PStar rStar πStar ↔ ∀ π : FhHistoryPolicy S A,
      fhTrajValue H rStar PStar π ≤ fhTrajValue H rStar PStar πStar := Iff.rfl

/-- Membership in `Θ_st(C)`: `[0, 1]`-bounded trajectory rewards and some optimal policy with
per-step concentrability at most `C`. -/
def InThetaSt [Fintype S] [Fintype A] (C : ℝ) (H : ℕ) (PStar : FhTransition S A)
    (rStar : Traj S A H → ℝ) (μ₀ : PMF (Traj S A H)) : Prop :=
  (∀ τ, rStar τ ∈ Set.Icc (0 : ℝ) 1) ∧ ∃ πStar : FhHistoryPolicy S A,
    IsOptPolicy H PStar rStar πStar ∧ stepConc H PStar πStar μ₀ ≤ ENNReal.ofReal C

/-- Characterization of `InThetaSt`. -/
@[simp] lemma inThetaSt_iff [Fintype S] [Fintype A] (C : ℝ) (H : ℕ)
    (PStar : FhTransition S A) (rStar : Traj S A H → ℝ) (μ₀ : PMF (Traj S A H)) :
    InThetaSt C H PStar rStar μ₀ ↔ (∀ τ, rStar τ ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ πStar : FhHistoryPolicy S A, IsOptPolicy H PStar rStar πStar ∧
        stepConc H PStar πStar μ₀ ≤ ENNReal.ofReal C := Iff.rfl

/-- Membership in `Θ̄_st(C)`: additive per-step trajectory rewards in `[0, 1]` and some optimal
policy with per-step concentrability at most `C`. -/
def InThetaStBar [Fintype S] [Fintype A] (C : ℝ) (H : ℕ) (PStar : FhTransition S A)
    (rStar : Traj S A H → ℝ) (μ₀ : PMF (Traj S A H)) : Prop :=
  (∃ rStep : ℕ → S → A → ℝ, rStar = fhAdditiveReward H rStep) ∧
    (∀ τ, rStar τ ∈ Set.Icc (0 : ℝ) 1) ∧
    ∃ πStar : FhHistoryPolicy S A,
      IsOptPolicy H PStar rStar πStar ∧ stepConc H PStar πStar μ₀ ≤ ENNReal.ofReal C

/-- Characterization of `InThetaStBar`. -/
@[simp] lemma inThetaStBar_iff [Fintype S] [Fintype A] (C : ℝ) (H : ℕ)
    (PStar : FhTransition S A) (rStar : Traj S A H → ℝ) (μ₀ : PMF (Traj S A H)) :
    InThetaStBar C H PStar rStar μ₀ ↔
      (∃ rStep : ℕ → S → A → ℝ, rStar = fhAdditiveReward H rStep) ∧
        (∀ τ, rStar τ ∈ Set.Icc (0 : ℝ) 1) ∧
        ∃ πStar : FhHistoryPolicy S A,
          IsOptPolicy H PStar rStar πStar ∧ stepConc H PStar πStar μ₀ ≤ ENNReal.ofReal C :=
  Iff.rfl

/-- Membership in `Θ̄_st(C)` implies membership in `Θ_st(C)`. -/
lemma inThetaSt_of_inThetaStBar [Fintype S] [Fintype A] {C : ℝ} {H : ℕ}
    {PStar : FhTransition S A} {rStar : Traj S A H → ℝ} {μ₀ : PMF (Traj S A H)}
    (h : InThetaStBar C H PStar rStar μ₀) : InThetaSt C H PStar rStar μ₀ := h.2

/-- Membership in `Θ_tr(C)`: `[0, 1]`-bounded trajectory rewards and some optimal policy with
per-trajectory concentrability at most `C`. -/
def InThetaTr [Fintype S] [Fintype A] (C : ℝ) (H : ℕ) (PStar : FhTransition S A)
    (rStar : Traj S A H → ℝ) (μ₀ : PMF (Traj S A H)) : Prop :=
  (∀ τ, rStar τ ∈ Set.Icc (0 : ℝ) 1) ∧ ∃ πStar : FhHistoryPolicy S A,
    IsOptPolicy H PStar rStar πStar ∧ trajConc H PStar πStar μ₀ ≤ ENNReal.ofReal C

/-- Characterization of `InThetaTr`. -/
@[simp] lemma inThetaTr_iff [Fintype S] [Fintype A] (C : ℝ) (H : ℕ)
    (PStar : FhTransition S A) (rStar : Traj S A H → ℝ) (μ₀ : PMF (Traj S A H)) :
    InThetaTr C H PStar rStar μ₀ ↔ (∀ τ, rStar τ ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ πStar : FhHistoryPolicy S A, IsOptPolicy H PStar rStar πStar ∧
        trajConc H PStar πStar μ₀ ≤ ENNReal.ofReal C := Iff.rfl

private lemma sigmoid_mem_Icc (x : ℝ) : Real.sigmoid x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(Real.sigmoid_pos x).le, (Real.sigmoid_lt_one x).le⟩

end LowerBoundDefs

/-! ### 2. Stay-In-State MDPs, Two-Point PMFs, and Proposition `prop_tr` -/

section StayAndPropTr

private def stayTransition {S : Type u} {A : Type v} (ρ₀ : PMF S) : FhTransition S A :=
  { init := ρ₀, step := fun _ s _ ↦ PMF.pure s }

private def twoPointPMF {α : Type*} (x y : α) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : PMF α :=
  (bernoulliReal p hp).map (fun b ↦ if b then x else y)

private lemma twoPointPMF_apply_eq_left {α : Type*} {x y : α} (hxy : x ≠ y) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : twoPointPMF x y p hp x = ENNReal.ofReal p := by
  classical rw [twoPointPMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hxy, bernoulliReal_def, PMF.ofFintype_apply]

private lemma twoPointPMF_apply_eq_right {α : Type*} {x y : α} (hxy : x ≠ y) {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : twoPointPMF x y p hp y = ENNReal.ofReal (1 - p) := by
  classical rw [twoPointPMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hxy.symm, bernoulliReal_def, PMF.ofFintype_apply]

private lemma twoPointPMF_apply_of_ne {α : Type*} {x y z : α} (hzx : z ≠ x) (hzy : z ≠ y)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : twoPointPMF x y p hp z = 0 := by
  classical rw [twoPointPMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp [hzx, hzy]

private lemma half_mem_Icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private def threePointPMF {α : Type*} (x₁ x₂ x₃ : α) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    PMF α :=
  (bernoulliReal q hq).bind fun b ↦
    if b then twoPointPMF x₁ x₂ (1 / 2) half_mem_Icc else PMF.pure x₃

private lemma threePointPMF_eval {α : Type*} (x₁ x₂ x₃ : α) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (z : α) :
    threePointPMF x₁ x₂ x₃ q hq z = ENNReal.ofReal q * twoPointPMF x₁ x₂ (1 / 2) half_mem_Icc z +
      ENNReal.ofReal (1 - q) * PMF.pure x₃ z := by
  rw [threePointPMF, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [bernoulliReal_def, PMF.ofFintype_apply]

private lemma threePointPMF_left {α : Type*} {x₁ x₂ x₃ : α} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    threePointPMF x₁ x₂ x₃ q hq x₁ = ENNReal.ofReal (q / 2) := by
  rw [threePointPMF_eval, twoPointPMF_apply_eq_left h12 half_mem_Icc, PMF.pure_apply_of_ne _ _ h13,
    mul_zero, add_zero, ← ENNReal.ofReal_mul hq.1]; congr 1; ring

private lemma threePointPMF_mid {α : Type*} {x₁ x₂ x₃ : α} (h12 : x₁ ≠ x₂) (h23 : x₂ ≠ x₃)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    threePointPMF x₁ x₂ x₃ q hq x₂ = ENNReal.ofReal (q / 2) := by
  rw [threePointPMF_eval, twoPointPMF_apply_eq_right h12 half_mem_Icc,
    PMF.pure_apply_of_ne _ _ h23, mul_zero, add_zero, ← ENNReal.ofReal_mul hq.1]; congr 1; ring

private lemma threePointPMF_right {α : Type*} {x₁ x₂ x₃ : α} (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    threePointPMF x₁ x₂ x₃ q hq x₃ = ENNReal.ofReal (1 - q) := by
  rw [threePointPMF_eval, twoPointPMF_apply_of_ne h13.symm h23.symm half_mem_Icc, mul_zero,
    zero_add, PMF.pure_apply_self, mul_one]

private lemma threePointPMF_of_ne {α : Type*} {x₁ x₂ x₃ z : α} (h1 : z ≠ x₁) (h2 : z ≠ x₂)
    (h3 : z ≠ x₃) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    threePointPMF x₁ x₂ x₃ q hq z = 0 := by
  rw [threePointPMF_eval, twoPointPMF_apply_of_ne h1 h2 half_mem_Icc,
    PMF.pure_apply_of_ne _ _ h3, mul_zero, mul_zero, add_zero]

private lemma fhStateVisitationPMF_stay {S : Type u} {A : Type v} (H : ℕ) (ρ₀ : PMF S)
    (π : FhHistoryPolicy S A) (h : Fin H) :
    fhStateVisitationPMF H (stayTransition ρ₀) π h = ρ₀ := by
  rcases h with ⟨n, hn⟩; induction n with
  | zero => exact fhStateVisitationPMF_zero (stayTransition ρ₀) π hn
  | succ k ih =>
    rw [fhStateVisitationPMF_succ (stayTransition ρ₀) π hn]
    change (fhVisitationPMF H (stayTransition ρ₀) π ⟨k, by omega⟩).bind (PMF.pure ∘ Prod.fst) = ρ₀
    rw [PMF.bind_pure_comp, ← fhStateVisitationPMF_eq_map_fst]; exact ih (by omega)

private lemma fhVisitationPMF_stay_markov {S : Type u} {A : Type v} (H : ℕ) (ρ₀ : PMF S)
    (π : FhMarkovPolicy S A) (h : Fin H) (s : S) (a : A) :
    fhVisitationPMF H (stayTransition ρ₀) π.toHistoryPolicy h (s, a) = ρ₀ s * π h.1 s a := by
  classical
  rw [fhVisitationPMF_markov, fhStateVisitationPMF_stay, PMF.bind_apply,
    tsum_eq_single s (fun _ hs' ↦ by simp [PMF.map_apply, hs'.symm]),
    PMF.map_apply, tsum_eq_single a (fun _ ha' ↦ by simp [ha'.symm])]; simp

private lemma fhTrajPMF_toReal_le_init_stay {S : Type u} {A : Type v} {H : ℕ} (hH : 0 < H)
    (ρ₀ : PMF S) (π : FhHistoryPolicy S A) (τ : Traj S A H) :
    (fhTrajPMF H (stayTransition ρ₀) π τ).toReal ≤ (ρ₀ (τ ⟨0, hH⟩).1).toReal := by
  classical
  conv_rhs => rw [← fhStateVisitationPMF_stay H ρ₀ π ⟨0, hH⟩]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [fhStateVisitationPMF_def, PMF.map_apply]
  exact (le_tsum (fun τ' : Traj S A H ↦ if (τ ⟨0, hH⟩).1 = (τ' ⟨0, hH⟩).1 then
    fhTrajPMF H (stayTransition ρ₀) π τ' else 0) τ).trans_eq' (by simp)

private lemma snoc_eq_iff {S : Type u} {A : Type v} {n : ℕ} (h : FhHistory S A n) (a : A)
    (τ : Fin (n + 1) → S × A) : τ = Fin.snoc h.1 (h.2, a) ↔
      h = (fun i ↦ τ i.castSucc, (τ (Fin.last n)).1) ∧ a = (τ (Fin.last n)).2 := by
  constructor
  · intro heq; exact ⟨Prod.ext (funext fun i ↦ by
        simpa [Fin.snoc_castSucc] using congrArg (fun f ↦ f i.castSucc) heq.symm)
      (by simpa using congrArg (fun f ↦ (f (Fin.last n)).1) heq.symm),
      by simpa using congrArg (fun f ↦ (f (Fin.last n)).2) heq.symm⟩
  · rintro ⟨rfl, rfl⟩; exact (funext (Fin.lastCases (by simp) fun i ↦ by simp)).symm

private lemma fhPrefixPMF_stay_apply {S : Type u} {A : Type v} [DecidableEq S]
    (ρ₀ : PMF S) (π : FhMarkovPolicy S A) (t : ℕ) (h : FhHistory S A t) :
    fhPrefixPMF (stayTransition ρ₀) π.toHistoryPolicy t h =
      if ∀ i : Fin t, (h.1 i).1 = h.2 then ρ₀ h.2 * ∏ i : Fin t, π i.1 h.2 (h.1 i).2
      else 0 := by
  classical
  induction t with
  | zero =>
    rcases h with ⟨pref, s⟩
    rw [fhPrefixPMF_zero, PMF.map_apply, tsum_eq_single s (fun _ hs' ↦ by simp [hs'.symm])]
    simp [Subsingleton.elim pref Fin.elim0, stayTransition]
  | succ n ih =>
    rcases h with ⟨pref, s⟩; rw [fhPrefixPMF_succ, PMF.bind_apply]
    let pref0 : Fin n → S × A := fun i ↦ pref i.castSucc
    have hinner (h' : FhHistory S A n) : ((π.toHistoryPolicy n h').bind fun a ↦
        ((stayTransition ρ₀).step n h'.2 a).map fun s'' ↦ (Fin.snoc h'.1 (h'.2, a), s''))
          (pref, s) =
        if h' = (pref0, s) ∧ (pref (Fin.last n)).1 = s then π n s (pref (Fin.last n)).2
        else 0 := by
      simp_rw [FhMarkovPolicy.toHistoryPolicy_apply, PMF.bind_apply, stayTransition, PMF.pure_map,
        PMF.pure_apply, Prod.mk.injEq, snoc_eq_iff]
      by_cases hc : h' = (pref0, s) ∧ (pref (Fin.last n)).1 = s
      · rcases hc with ⟨rfl, hs⟩; simp only [pref0, hs, true_and, and_true, ↓reduceIte]
        rw [tsum_eq_single (pref (Fin.last n)).2 (fun _ ha ↦ by simp [ha])]; simp
      · simp only [hc, ↓reduceIte]; rw [tsum_eq_zero_iff]; intro a; split_ifs with heq
        · have hs : (pref (Fin.last n)).1 = s := by
            simpa using (congrArg Prod.snd heq.1.1).symm.trans heq.2.symm
          exact absurd ⟨by rw [heq.1.1, hs], hs⟩ hc
        · simp
    simp_rw [hinner]; by_cases hlast : (pref (Fin.last n)).1 = s
    · rw [tsum_eq_single (pref0, s) (fun _ hh' ↦ by simp [hh'])]
      simp only [hlast, true_and, ↓reduceIte, ih (pref0, s)]
      by_cases hprev : ∀ i : Fin n, (pref0 i).1 = s
      · have hall : ∀ i : Fin (n + 1), (pref i).1 = s := Fin.forall_fin_succ'.mpr ⟨hprev, hlast⟩
        split_ifs; change ρ₀ s * (∏ i : Fin n, π i.1 s (pref0 i).2) *
          π n s (pref (Fin.last n)).2 = ρ₀ s * ∏ i : Fin (n + 1), π i.1 s (pref i).2
        rw [mul_assoc, Fin.prod_univ_castSucc]; rfl
      · simp [show ¬ ∀ i : Fin (n + 1), (pref i).1 = s from fun h ↦ hprev fun i ↦ h i.castSucc,
          hprev]
    · simp [show ¬ ∀ i : Fin (n + 1), (pref i).1 = s from fun h ↦ hlast (h (Fin.last n)), hlast]

private lemma fhTrajPMF_stay_apply {S : Type u} {A : Type v} [DecidableEq S]
    (k : ℕ) (ρ₀ : PMF S) (π : FhMarkovPolicy S A) (τ : Traj S A (k + 1)) :
    fhTrajPMF (k + 1) (stayTransition ρ₀) π.toHistoryPolicy τ =
      if ∀ i : Fin (k + 1), (τ i).1 = (τ 0).1 then
        ρ₀ (τ 0).1 * ∏ i : Fin (k + 1), π i.1 (τ 0).1 (τ i).2 else 0 := by
  classical
  rw [fhTrajPMF_succ, PMF.bind_apply]
  let pref0 : Fin k → S × A := fun i ↦ τ i.castSucc; let s_last : S := (τ (Fin.last k)).1
  have hinner (h : FhHistory S A k) : ((π.toHistoryPolicy k h).map fun a ↦
      Fin.snoc h.1 (h.2, a)) τ = if h = (pref0, s_last) then π k s_last (τ (Fin.last k)).2
      else 0 := by
    simp_rw [FhMarkovPolicy.toHistoryPolicy_apply, PMF.map_apply, snoc_eq_iff]
    by_cases hh : h = (pref0, s_last)
    · subst hh; simp only [pref0, s_last, true_and, ↓reduceIte]
      rw [tsum_eq_single (τ (Fin.last k)).2 (fun _ ha ↦ by simp [ha])]; simp
    · simp [hh, pref0, s_last]
  simp_rw [hinner]; rw [tsum_eq_single (pref0, s_last) (fun _ hh ↦ by simp [hh])]
  simp only [↓reduceIte, fhPrefixPMF_stay_apply]; by_cases hconst : ∀ i : Fin (k + 1), (τ i).1 =
    (τ 0).1
  · have hs_eq : s_last = (τ 0).1 := hconst (Fin.last k)
    have hprev : ∀ i : Fin k, (pref0 i).1 = s_last := fun i ↦ (hconst i.castSucc).trans hs_eq.symm
    split_ifs; change ρ₀ s_last * (∏ i : Fin k, π i.1 s_last (pref0 i).2) *
      π k s_last (τ (Fin.last k)).2 = ρ₀ (τ 0).1 * ∏ i : Fin (k + 1), π i.1 (τ 0).1 (τ i).2
    rw [hs_eq, mul_assoc, Fin.prod_univ_castSucc]; rfl
  · simp [hconst, show ¬ ∀ i : Fin k, (pref0 i).1 = s_last from fun h ↦ hconst <| by
      have h0 : (τ 0).1 = s_last := by cases k with | zero => rfl | succ m => exact h 0
      rw [h0]; exact Fin.forall_fin_succ'.mpr ⟨h, rfl⟩]

private lemma fhTrajPMF_stay_det {S : Type u} {A : Type v} [DecidableEq S] [DecidableEq A]
    (k : ℕ) (ρ₀ : PMF S) (π : FhDetMarkovPolicy S A) (τ : Traj S A (k + 1)) :
    fhTrajPMF (k + 1) (stayTransition ρ₀) π.toHistoryPolicy τ =
      if ∀ i : Fin (k + 1), τ i = ((τ 0).1, π i.1 (τ 0).1) then ρ₀ (τ 0).1 else 0 := by
  classical
  rw [FhDetMarkovPolicy.toHistoryPolicy_def, fhTrajPMF_stay_apply]
  by_cases hdet : ∀ i : Fin (k + 1), τ i = ((τ 0).1, π i.1 (τ 0).1)
  · have hconst : ∀ i : Fin (k + 1), (τ i).1 = (τ 0).1 := fun i ↦ by rw [hdet i]
    have hprod : ∏ i : Fin (k + 1), π.toMarkovPolicy i.1 (τ 0).1 (τ i).2 = 1 :=
      Finset.prod_eq_one fun i _ ↦ by rw [FhDetMarkovPolicy.toMarkovPolicy_apply,
        congrArg Prod.snd (hdet i), PMF.pure_apply_self]
    split_ifs; rw [hprod, mul_one]
  · split_ifs with hconst
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp fun hall ↦ hdet fun i ↦ Prod.ext (hconst i) (hall i)
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by
        rw [FhDetMarkovPolicy.toMarkovPolicy_apply]
        exact PMF.pure_apply_of_ne _ _ hi₀), mul_zero]
    · rfl

/-- **Proposition 2 (`prop:tr`)**: For any finite state/action spaces with `1 ≤ |S|`, `2 ≤ |A|`,
horizon `1 ≤ H`, and `1 ≤ C`, there exist an MDP transition `PStar`, Markov policy `πTar`, and
data distribution `μ₀` such that `C_st = C` while `C_tr = C ^ H` (`known.tex:182-185`; note `v2`
`proof_lower.tex:259-299` gives a `C_tr = ∞` construction while `prop_tr` proves `C_tr = C ^ H`). -/
theorem prop_tr {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    (hS : 1 ≤ Fintype.card S) (hA : 2 ≤ Fintype.card A)
    {H : ℕ} (hH : 1 ≤ H) {C : ℝ} (hC : 1 ≤ C) :
    ∃ (PStar : FhTransition S A) (πTar : FhMarkovPolicy S A) (μ₀ : PMF (Traj S A H)),
      stepConc H PStar πTar.toHistoryPolicy μ₀ = ENNReal.ofReal C ∧
      trajConc H PStar πTar.toHistoryPolicy μ₀ = ENNReal.ofReal (C ^ H) := by
  classical
  obtain ⟨s₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card S)
  obtain ⟨a₁, a₂, ha⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card A)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hH; have hC_pos : 0 < C := by linarith
  have hp : 1 / C ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ hC hC_pos.le⟩
  let PStar : FhTransition S A := stayTransition (PMF.pure s₀)
  let πTarDet : FhDetMarkovPolicy S A := fun _ _ ↦ a₁
  let πTar : FhMarkovPolicy S A := πTarDet.toMarkovPolicy
  let πb : FhMarkovPolicy S A := fun _ _ ↦ twoPointPMF a₁ a₂ (1 / C) hp
  let μ₀ : PMF (Traj S A (k + 1)) := fhTrajPMF (k + 1) PStar πb.toHistoryPolicy
  have hinv_C : (1 : ℝ≥0∞) / ENNReal.ofReal (1 / C) = ENNReal.ofReal C := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos hC_pos, inv_inv]
  have hvis0 (h) : fhVisitationPMF (k + 1) PStar πTar.toHistoryPolicy h (s₀, a₁) /
      fhVisitationPMF (k + 1) PStar πb.toHistoryPolicy h (s₀, a₁) = ENNReal.ofReal C := by
    rw [fhVisitationPMF_stay_markov, fhVisitationPMF_stay_markov]
    dsimp only [πTar, πb]; rw [FhDetMarkovPolicy.toMarkovPolicy_apply]; dsimp only [πTarDet]
    rw [PMF.pure_apply_self, PMF.pure_apply_self, one_mul, one_mul, twoPointPMF_apply_eq_left ha hp,
      hinv_C]
  refine ⟨PStar, πTar, μ₀, ?_, ?_⟩
  · rw [stepConc_def]; refine le_antisymm (iSup_le fun h ↦ iSup_le fun ⟨s, a⟩ ↦ ?_)
      (le_iSup_of_le 0 (le_iSup_of_le (s₀, a₁) (by
        rw [← fhVisitationPMF_def (k + 1) PStar πb.toHistoryPolicy 0]; exact (hvis0 0).ge)))
    rw [← fhVisitationPMF_def (k + 1) PStar πb.toHistoryPolicy h]; by_cases hs : s = s₀
    · subst hs; by_cases ha1 : a = a₁
      · subst ha1; exact (hvis0 h).le
      · rw [fhVisitationPMF_stay_markov]; simp [πTar, πTarDet,
        FhDetMarkovPolicy.toMarkovPolicy_apply, ha1]
    · rw [fhVisitationPMF_stay_markov]; simp [hs]
  · rw [trajConc_def]; let τStar : Traj S A (k + 1) := fun _ ↦ (s₀, a₁)
    have htar_star : fhTrajPMF (k + 1) PStar πTar.toHistoryPolicy τStar = 1 := by
      rw [← FhDetMarkovPolicy.toHistoryPolicy_def πTarDet, fhTrajPMF_stay_det]; simp [πTarDet,
        τStar]
    have hμ_star : μ₀ τStar = (ENNReal.ofReal (1 / C)) ^ (k + 1) := by
      dsimp only [μ₀]; rw [fhTrajPMF_stay_apply]; split_ifs with h1
      · dsimp only [PStar, πb, τStar]; rw [PMF.pure_apply_self, one_mul, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, twoPointPMF_apply_eq_left ha hp]
      · exact absurd (fun _ ↦ rfl) h1
    have hpow_C : (1 : ℝ≥0∞) / (ENNReal.ofReal (1 / C)) ^ (k + 1) =
      ENNReal.ofReal (C ^ (k + 1)) := by
      rw [one_div, ENNReal.inv_pow, ← one_div, hinv_C, ENNReal.ofReal_pow hC_pos.le]
    refine le_antisymm (iSup_le fun τ ↦ ?_) (le_iSup_of_le τStar (by rw [htar_star, hμ_star,
      hpow_C]))
    by_cases hτ : τ = τStar
    · subst hτ; rw [htar_star, hμ_star, hpow_C]
    · rw [show fhTrajPMF (k + 1) PStar πTar.toHistoryPolicy τ = 0 by
        rw [← FhDetMarkovPolicy.toHistoryPolicy_def πTarDet, fhTrajPMF_stay_det]; split_ifs with hc
        · exact PMF.pure_apply_of_ne _ _ fun hs ↦ hτ (funext fun i ↦ (hc i).trans (by rw [hs]))
        · rfl, ENNReal.zero_div]; exact zero_le

/-- Specialization of `prop_tr` to canonical `Fin S` and `Fin A` spaces. -/
theorem prop_tr_fin (S A H : ℕ) (hS : 1 ≤ S) (hA : 2 ≤ A) (hH : 1 ≤ H) {C : ℝ} (hC : 1 ≤ C) :
    ∃ (PStar : FhTransition (Fin S) (Fin A)) (πTar : FhMarkovPolicy (Fin S) (Fin A))
      (μ₀ : PMF (Traj (Fin S) (Fin A) H)),
      stepConc H PStar πTar.toHistoryPolicy μ₀ = ENNReal.ofReal C ∧
      trajConc H PStar πTar.toHistoryPolicy μ₀ = ENNReal.ofReal (C ^ H) :=
  prop_tr (S := Fin S) (A := Fin A) (by simpa) (by simpa) hH hC

end StayAndPropTr

/-! ### 3. Bernoulli-Sigmoid KL Bound and Two-Point Minimax Reduction -/

section KLAndMinimax

private lemma sigmoid_sub_sigmoid_neg_le (x : ℝ) (hx : 0 ≤ x) :
    Real.sigmoid x - Real.sigmoid (-x) ≤ x / 2 := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.sigmoid
      (fun y ↦ Real.sigmoid y * (1 - Real.sigmoid y)) (by linarith : -x < x)
      continuous_sigmoid.continuousOn fun y _ ↦ Real.hasDerivAt_sigmoid y
    have hderiv_le : Real.sigmoid c * (1 - Real.sigmoid c) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (Real.sigmoid c - 1 / 2)]
    rw [hc, div_le_iff₀ (by linarith : 0 < x - -x)] at hderiv_le; linarith

private lemma klDiv_bernoulli_sigmoid_any_le (a : ℝ) :
    klDiv (bernoulliReal (Real.sigmoid a) (sigmoid_mem_Icc a)).toMeasure
      (bernoulliReal (Real.sigmoid (-a)) (sigmoid_mem_Icc (-a))).toMeasure ≤
      ENNReal.ofReal (a ^ 2 / 2) := by
  let p := bernoulliReal (Real.sigmoid a) (sigmoid_mem_Icc a)
  let q := bernoulliReal (Real.sigmoid (-a)) (sigmoid_mem_Icc (-a))
  have hn1 : 1 - Real.sigmoid a = Real.sigmoid (-a) := (Real.sigmoid_neg a).symm
  have hn2 : 1 - Real.sigmoid (-a) = Real.sigmoid a := by rw [Real.sigmoid_neg a]; ring
  have hq_ne : ∀ b : Bool, q.toMeasure {b} ≠ 0 := fun b ↦ by
    rw [PMF.toMeasure_apply_singleton q b (measurableSet_singleton b)]
    cases b <;> dsimp [q] <;> rw [bernoulliReal_def, PMF.ofFintype_apply]
    · simp only [Bool.false_eq_true, ↓reduceIte,
      hn2]; exact (ENNReal.ofReal_pos.mpr (Real.sigmoid_pos a)).ne'
    · simp only [↓reduceIte]; exact (ENNReal.ofReal_pos.mpr (Real.sigmoid_pos (-a))).ne'
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton (μ := p.toMeasure) (ν := q.toMeasure) hq_ne]
  have hpm (m : PMF Bool) (b : Bool) : m.toMeasure.real {b} = (m b).toReal := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton m b (measurableSet_singleton b)]
  rw [Fintype.sum_bool, probReal_univ, probReal_univ, add_sub_cancel_right]
  simp only [hpm, p, q, bernoulliReal_true_toReal, bernoulliReal_false_toReal, hn1, hn2]
  rw [show Real.log (Real.sigmoid a / Real.sigmoid (-a)) =
    a by rw [Real.sigmoid_neg a]; exact Real.log_sigmoid_div_one_sub a,
    show Real.log (Real.sigmoid (-a) / Real.sigmoid a) =
      -a by rw [← hn2]; exact Real.log_sigmoid_div_one_sub (-a),
    show Real.sigmoid a * a + Real.sigmoid (-a) * (-a) =
      (Real.sigmoid a - Real.sigmoid (-a)) * a by ring]
  refine ENNReal.ofReal_le_ofReal ?_; rcases le_total 0 a with ha | ha
  · nlinarith [sigmoid_sub_sigmoid_neg_le a ha]
  · have hsub := sigmoid_sub_sigmoid_neg_le (-a) (by linarith); rw [neg_neg] at hsub; nlinarith

/-- Quadratic upper bound `x ^ 2 / 2` on the KL divergence between `Bern(σ(x))` and
`Bern(σ(-x))`. -/
lemma klDiv_bernoulli_sigmoid_le (x : ℝ) (_hx : 0 ≤ x) :
    klDiv (bernoulliReal (Real.sigmoid x)
        (Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩)).toMeasure
      (bernoulliReal (Real.sigmoid (-x))
        (Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg (-x), Real.sigmoid_le_one (-x)⟩)).toMeasure ≤
      ENNReal.ofReal (x ^ 2 / 2) := klDiv_bernoulli_sigmoid_any_le x

private lemma trajSamplePMF_apply {S : Type u} {A : Type v} {H : ℕ}
    (μ₀ μ₁ : PMF (Traj S A H)) (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1)
    (rStar : Traj S A H → ℝ) (z : (Traj S A H × Traj S A H) × Bool) :
    trajSamplePMF μ₀ μ₁ Φ hΦ rStar z =
      μ₀ z.1.1 * μ₁ z.1.2 * prefPMF Φ hΦ rStar z.1.1 z.1.2 z.2 := by
  classical
  rcases z with ⟨⟨τ₀, τ₁⟩, o⟩
  rw [trajSamplePMF_def, PMF.bind_apply,
    tsum_eq_single (τ₀, τ₁) (fun _ hp ↦ by rw [PMF.map_apply]; simp [hp.symm]),
    PMF.bind_apply, tsum_eq_single τ₀ (fun _ h ↦ by rw [PMF.map_apply]; simp [h.symm]),
    PMF.map_apply, tsum_eq_single τ₁ (fun _ h ↦ by simp [h.symm])]
  simp only [↓reduceIte,
    PMF.map_apply]; rw [tsum_eq_single o (fun _ h ↦ by simp [h.symm])]; simp [mul_assoc]

private lemma prefPMF_sigmoid_ne_zero {S : Type u} {A : Type v} {H : ℕ}
    (r : Traj S A H → ℝ) (τ₀ τ₁ : Traj S A H) (b : Bool) :
    prefPMF Real.sigmoid sigmoid_mem_Icc r τ₀ τ₁ b ≠ 0 := by
  rw [prefPMF_def, bernoulliReal_def, PMF.ofFintype_apply]; cases b
  · simp only [Bool.false_eq_true, ↓reduceIte,
      show (1 : ℝ) - Real.sigmoid (r τ₁ - r τ₀) =
        Real.sigmoid (-(r τ₁ - r τ₀)) from (Real.sigmoid_neg _).symm]
    exact (ENNReal.ofReal_pos.mpr (Real.sigmoid_pos _)).ne'
  · simp only [↓reduceIte]; exact (ENNReal.ofReal_pos.mpr (Real.sigmoid_pos _)).ne'

private lemma klDiv_pmf_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p q : PMF α) (hac : ∀ x, q x = 0 → p x = 0) :
    klDiv p.toMeasure q.toMeasure =
      ∑ x : α, ENNReal.ofReal (klFun ((p x).toReal / (q x).toReal)) * q x := by
  have h_ac : p.toMeasure ≪ q.toMeasure := fun s hqs ↦ by
    rw [PMF.toMeasure_apply_fintype, Finset.sum_eq_zero_iff] at hqs ⊢
    intro x hx; by_cases hxs : x ∈ s
    · have hqx := hqs x hx; simp only [Set.indicator_of_mem hxs] at hqx ⊢; exact hac x hqx
    · simp [Set.indicator_of_notMem hxs]
  rw [klDiv_eq_lintegral_klFun_of_ac h_ac,
    lintegral_fintype]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.toMeasure_apply_singleton q x (measurableSet_singleton x)]; by_cases hqx : q x = 0
  · simp [hqx]
  · rw [Measure.rnDeriv_eq_measure_singleton_div
      (by simpa [PMF.toMeasure_apply_singleton] using hqx) (measure_ne_top _ _),
      PMF.toMeasure_apply_singleton p x (measurableSet_singleton x),
      PMF.toMeasure_apply_singleton q x (measurableSet_singleton x), ENNReal.toReal_div]

private lemma klDiv_trajSamplePMF_twoPoint_le {S : Type u} {A : Type v} [Finite S]
    [Finite A] [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [MeasurableSpace A]
    [DiscreteMeasurableSpace S] [DiscreteMeasurableSpace A] {H : ℕ}
    (μ₀ : PMF (Traj S A H)) (τStar : Traj S A H) (x : ℝ) :
    let r₁ : Traj S A H → ℝ := fun τ ↦ if τ = τStar then 1 / 2 + x else 1 / 2
    let r₂ : Traj S A H → ℝ := fun τ ↦ if τ = τStar then 1 / 2 - x else 1 / 2
    klDiv (trajSamplePMF μ₀ μ₀ Real.sigmoid sigmoid_mem_Icc r₁).toMeasure
        (trajSamplePMF μ₀ μ₀ Real.sigmoid sigmoid_mem_Icc r₂).toMeasure ≤
      ENNReal.ofReal ((μ₀ τStar).toReal * (1 - (μ₀ τStar).toReal) * x ^ 2) := by
  classical
  let _ := Fintype.ofFinite S; let _ := Fintype.ofFinite A; intro r₁ r₂
  let p := trajSamplePMF μ₀ μ₀ Real.sigmoid sigmoid_mem_Icc r₁
  let q := trajSamplePMF μ₀ μ₀ Real.sigmoid sigmoid_mem_Icc r₂
  have hac : ∀ z, q z = 0 → p z = 0 := fun z hqz ↦ by
    dsimp only [p, q] at hqz ⊢; rw [trajSamplePMF_apply] at hqz ⊢
    rcases mul_eq_zero.mp hqz with hμ | hpref
    · rw [hμ, zero_mul]
    · exact absurd hpref (prefPMF_sigmoid_ne_zero r₂ z.1.1 z.1.2 z.2)
  change klDiv p.toMeasure q.toMeasure ≤ _
  rw [klDiv_pmf_eq_sum p q hac, Fintype.sum_prod_type, Fintype.sum_prod_type]
  let δ : Traj S A H → ℝ := fun τ ↦ if τ = τStar then x else 0
  let f : Traj S A H → Traj S A H → ℝ≥0∞ := fun τ₀ τ₁ ↦
    if (τ₀ = τStar ∧ τ₁ ≠ τStar) ∨ (τ₀ ≠ τStar ∧ τ₁ = τStar) then
      μ₀ τ₀ * μ₀ τ₁ * ENNReal.ofReal (x ^ 2 / 2) else 0
  have hterm (τ₀ τ₁ : Traj S A H) :
      (∑ b : Bool, ENNReal.ofReal (klFun ((p ((τ₀, τ₁), b)).toReal /
          (q ((τ₀, τ₁), b)).toReal)) * q ((τ₀, τ₁), b)) ≤ f τ₀ τ₁ := by
    by_cases hμ : μ₀ τ₀ * μ₀ τ₁ = 0
    · simp [q, trajSamplePMF_apply, hμ]
    · let c := μ₀ τ₀ * μ₀ τ₁
      have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hμ
        (ENNReal.mul_ne_top (PMF.apply_ne_top μ₀ τ₀) (PMF.apply_ne_top μ₀ τ₁))
      have hsum_eq : (∑ b : Bool, ENNReal.ofReal (klFun ((p ((τ₀, τ₁), b)).toReal /
            (q ((τ₀, τ₁), b)).toReal)) * q ((τ₀, τ₁), b)) =
          c * klDiv (prefPMF Real.sigmoid sigmoid_mem_Icc r₁ τ₀ τ₁).toMeasure
            (prefPMF Real.sigmoid sigmoid_mem_Icc r₂ τ₀ τ₁).toMeasure := by
        rw [klDiv_pmf_eq_sum _ _ (fun b hb ↦ absurd hb (prefPMF_sigmoid_ne_zero r₂ τ₀ τ₁ b)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_; dsimp only [p, q]; simp_rw [trajSamplePMF_apply,
          ENNReal.toReal_mul]
        rw [show (μ₀ τ₀).toReal * (μ₀ τ₁).toReal = c.toReal from ENNReal.toReal_mul.symm,
          mul_div_mul_left _ _ hc_pos.ne']; dsimp only [c]; ring
      have h1m : prefPMF Real.sigmoid sigmoid_mem_Icc r₁ τ₀ τ₁ =
          bernoulliReal (Real.sigmoid (δ τ₁ - δ τ₀)) (sigmoid_mem_Icc _) := by
        rw [prefPMF_def]; simp_rw [show r₁ τ₁ - r₁ τ₀ =
          δ τ₁ - δ τ₀ by dsimp [r₁, δ]; split_ifs <;> ring]
      have h2m : prefPMF Real.sigmoid sigmoid_mem_Icc r₂ τ₀ τ₁ =
          bernoulliReal (Real.sigmoid (-(δ τ₁ - δ τ₀))) (sigmoid_mem_Icc _) := by
        rw [prefPMF_def]; simp_rw [show r₂ τ₁ - r₂ τ₀ =
          -(δ τ₁ - δ τ₀) by dsimp [r₂, δ]; split_ifs <;> ring]
      rw [hsum_eq, h1m, h2m]
      refine (mul_le_mul_of_nonneg_left (klDiv_bernoulli_sigmoid_any_le (δ τ₁ -
        δ τ₀)) zero_le).trans_eq ?_
      by_cases h0 : τ₀ = τStar <;> by_cases h1 : τ₁ = τStar <;> simp [f, c, δ, h0, h1]
  refine (Finset.sum_le_sum fun τ₀ _ ↦ Finset.sum_le_sum fun τ₁ _ ↦ hterm τ₀ τ₁).trans ?_
  have hsum_split : (∑ τ₀ : Traj S A H, ∑ τ₁ : Traj S A H, f τ₀ τ₁) =
      2 * μ₀ τStar * (∑ τ ∈ Finset.univ.erase τStar, μ₀ τ) * ENNReal.ofReal (x ^ 2 / 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ τStar)]
    have hs0 : (∑ τ₁ : Traj S A H, f τStar τ₁) =
        μ₀ τStar * (∑ τ ∈ Finset.univ.erase τStar, μ₀ τ) * ENNReal.ofReal (x ^ 2 / 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ τStar), show f τStar τStar = 0 by simp [f],
        zero_add, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun τ hτ ↦ by simp [f, (Finset.mem_erase.mp hτ).1, mul_assoc]
    have hs1 : (∑ τ₀ ∈ Finset.univ.erase τStar, ∑ τ₁ : Traj S A H, f τ₀ τ₁) =
        (∑ τ ∈ Finset.univ.erase τStar, μ₀ τ) * μ₀ τStar * ENNReal.ofReal (x ^ 2 / 2) := by
      rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun τ₀ hτ₀ ↦ by
        simp [f, (Finset.mem_erase.mp hτ₀).1, Finset.sum_ite_eq']
    rw [hs0, hs1]; ring
  have hcompl : ∑ τ ∈ Finset.univ.erase τStar, μ₀ τ = ENNReal.ofReal (1 - (μ₀ τStar).toReal) := by
    rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr fun τ _ ↦ PMF.apply_ne_top μ₀ τ),
      ENNReal.toReal_sum fun τ _ ↦ PMF.apply_ne_top μ₀ τ]; congr 1
    have h1 : ∑ τ : Traj S A H, (μ₀ τ).toReal = 1 := by
      rw [← ENNReal.toReal_sum fun τ _ ↦ PMF.apply_ne_top μ₀ τ,
        show ∑ τ : Traj S A H, μ₀ τ = 1 by simpa using PMF.tsum_coe μ₀, ENNReal.toReal_one]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ τStar)] at h1; linarith
  have hsub_nn : 0 ≤ 1 - (μ₀ τStar).toReal := sub_nonneg.mpr
    (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one μ₀ τStar))
  have h2m : 2 * μ₀ τStar = ENNReal.ofReal (2 * (μ₀ τStar).toReal) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]; norm_num
  rw [hsum_split, hcompl, h2m,
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) ENNReal.toReal_nonneg),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) hsub_nn)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

private lemma two_point_integral_lower_bound {X : Type*} [MeasurableSpace X] [Finite X]
    [MeasurableSingletonClass X] (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] (L₀ L₁ : X → ℝ) {Δ kl_bnd : ℝ} (hΔ : 0 ≤ Δ)
    (hkl_nonneg : 0 ≤ kl_bnd) (hkl : klDiv P₁ P₀ ≤ ENNReal.ofReal kl_bnd)
    (hsum : ∀ x, Δ ≤ L₀ x + L₁ x) (hnn₀ : ∀ x, 0 ≤ L₀ x) (hnn₁ : ∀ x, 0 ≤ L₁ x)
    (hint₀ : Integrable L₀ P₀) (hint₁ : Integrable L₁ P₁) :
    (Δ / 4) * (1 - Real.sqrt (kl_bnd / 2)) ≤ max (∫ x, L₀ x ∂P₀) (∫ x, L₁ x ∂P₁) := by
  let θhat : X → ℝ := fun x ↦ min Δ (L₀ x)
  have hpin := two_hypotheses_pinsker_lower_bound P₀ P₁ (by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hΔ]; linarith : 2 * (Δ / 2) ≤
        dist (0 : ℝ) Δ)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl) θhat (Set.toFinite _).measurableSet
  have hsub0 : {x | Δ / 2 ≤ dist (θhat x) (0 : ℝ)} ⊆ {x | Δ / 2 ≤ L₀ x} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, θhat] at hx ⊢
    rw [abs_of_nonneg (le_min hΔ (hnn₀ x))] at hx; exact hx.trans (min_le_right _ _)
  have hsub1 : {x | Δ / 2 ≤ dist (θhat x) Δ} ⊆ {x | Δ / 2 ≤ L₁ x} := fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, Real.dist_eq, θhat] at hx ⊢
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))] at hx
    rcases le_total Δ (L₀ x) with hle | hle
    · rw [min_eq_left hle, sub_self] at hx; exact hx.trans (hnn₁ x)
    · rw [min_eq_right hle] at hx; linarith [hsum x]
  have hhalf : 0 ≤ Δ / 2 := by linarith
  have hr0 := (mul_le_mul_of_nonneg_left (measureReal_mono hsub0) hhalf).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hnn₀) hint₀ (Δ / 2))
  have hr1 := (mul_le_mul_of_nonneg_left (measureReal_mono hsub1) hhalf).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hnn₁) hint₁ (Δ / 2))
  have hkl_real : (klDiv P₁ P₀).toReal ≤ kl_bnd := by
    simpa [ENNReal.toReal_ofReal hkl_nonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
  have hsqrt := Real.sqrt_le_sqrt (by linarith : (klDiv P₁ P₀).toReal / 2 ≤ kl_bnd / 2)
  have hstep1 : (Δ / 4) * (1 - Real.sqrt (kl_bnd / 2)) ≤
      (Δ / 2) * ((1 - Real.sqrt ((klDiv P₁ P₀).toReal / 2)) / 2) := by
    nlinarith [show (Δ / 4 : ℝ) = (Δ / 2) / 2 by ring]
  refine hstep1.trans ((mul_le_mul_of_nonneg_left hpin hhalf).trans ?_)
  rcases le_total (P₀.real {x | Δ / 2 ≤ dist (θhat x) (0 : ℝ)})
      (P₁.real {x | Δ / 2 ≤ dist (θhat x) Δ}) with hle | hle
  · rw [max_eq_right hle]; exact hr1.trans (le_max_right _ _)
  · rw [max_eq_left hle]; exact hr0.trans (le_max_left _ _)

end KLAndMinimax

/-! ### 4. Case 1 Disproof of Unclipped `thm:lower2` -/

section UnclippedDisproofs

private def suboptInt {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] (H N : ℕ) (PStar : FhTransition S A)
    (rStar : Traj S A H → ℝ) (μ₀ μ₁ : PMF (Traj S A H)) (πStar : FhHistoryPolicy S A)
    (hpi : TrajDataset S A H N → FhHistoryPolicy S A) : ℝ :=
  ∫ D, (fhTrajValue H rStar PStar πStar - fhTrajValue H rStar PStar (hpi D))
    ∂(trajDatasetMeasure μ₀ μ₁ Real.sigmoid sigmoid_mem_Icc rStar N)

private lemma trajSubopt_integral_mem_Icc {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSpace A] {H N : ℕ} {PStar : FhTransition S A}
    {rStar : Traj S A H → ℝ} (hr : ∀ τ, rStar τ ∈ Set.Icc (0 : ℝ) 1)
    {μ₀ μ₁ : PMF (Traj S A H)} {πStar : FhHistoryPolicy S A}
    (hopt : IsOptPolicy H PStar rStar πStar) (hpi : TrajDataset S A H N → FhHistoryPolicy S A) :
    0 ≤ suboptInt H N PStar rStar μ₀ μ₁ πStar hpi ∧
      suboptInt H N PStar rStar μ₀ μ₁ πStar hpi ≤ 1 := by
  by_cases hint : Integrable (fun D ↦ fhTrajValue H rStar PStar πStar -
      fhTrajValue H rStar PStar (hpi D))
      (trajDatasetMeasure μ₀ μ₁ Real.sigmoid sigmoid_mem_Icc rStar N)
  · refine ⟨integral_nonneg fun D ↦ sub_nonneg.mpr (hopt (hpi D)),
      (integral_mono hint (integrable_const (1 : ℝ)) fun D ↦ ?_).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])⟩
    linarith [fhTrajValue_le_const H (fun τ ↦ (hr τ).2) PStar πStar,
      fhTrajValue_nonneg H (fun τ ↦ (hr τ).1) PStar (hpi D)]
  · dsimp only [suboptInt]; rw [integral_undef hint]; norm_num

private lemma inThetaSt_and_inThetaTr_nonempty {S : Type u} {A : Type v} [Fintype S]
    [Fintype A] [Nonempty S] [Nonempty A] (H : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    ∃ (P₀ : FhTransition S A) (r₀ : Traj S A H → ℝ) (μ₀₀ : PMF (Traj S A H))
      (π₀ : FhHistoryPolicy S A), IsOptPolicy H P₀ r₀ π₀ ∧ (∀ τ, r₀ τ ∈ Set.Icc (0 : ℝ) 1) ∧
      stepConc H P₀ π₀ μ₀₀ ≤ ENNReal.ofReal C ∧ trajConc H P₀ π₀ μ₀₀ ≤ ENNReal.ofReal C := by
  let P₀ : FhTransition S A := stayTransition (PMF.pure (Classical.arbitrary S))
  let π₀ : FhHistoryPolicy S A := fun _ _ ↦ PMF.pure (Classical.arbitrary A)
  have h1C : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C := ENNReal.one_le_ofReal.mpr hC
  refine ⟨P₀, fun _ ↦ 0, fhTrajPMF H P₀ π₀, π₀, fun _ ↦ by simp, fun _ ↦ ⟨le_rfl, zero_le_one⟩,
    ?_, ?_⟩
  · rw [stepConc_def]; exact iSup_le fun h ↦ iSup_le fun _ ↦ by
      rw [← fhVisitationPMF_def H P₀ π₀ h]; exact ENNReal.div_self_le_one.trans h1C
  · rw [trajConc_def]; exact iSup_le fun _ ↦ ENNReal.div_self_le_one.trans h1C

private lemma unclipped_minimax_le_one {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    [Nonempty A] [MeasurableSpace S] [MeasurableSpace A] (μ₁ : PMF (Traj S A 1))
    (ΘPred : FhTransition S A → (Traj S A 1 → ℝ) → PMF (Traj S A 1) → Prop)
    (hne : ∃ P₀ r₀ μ₀₀ π₀, ΘPred P₀ r₀ μ₀₀ ∧ IsOptPolicy 1 P₀ r₀ π₀)
    (hr : ∀ P r μ, ΘPred P r μ → ∀ τ, r τ ∈ Set.Icc (0 : ℝ) 1) :
    ({x : (FhTransition S A × (Traj S A 1 → ℝ)) × PMF (Traj S A 1) |
      ΘPred x.1.1 x.1.2 x.2}).Nonempty ∧
    (∃ hpi : TrajDataset S A 1 1 → FhHistoryPolicy S A,
      ∀ PStar rStar μ₀ πStar, ΘPred PStar rStar μ₀ → IsOptPolicy 1 PStar rStar πStar →
        suboptInt 1 1 PStar rStar μ₀ μ₁ πStar hpi ≤ 1) ∧
    (⨅ hpi : TrajDataset S A 1 1 → FhHistoryPolicy S A,
      ⨆ inst : {x : ((FhTransition S A × (Traj S A 1 → ℝ)) × PMF (Traj S A 1)) ×
          FhHistoryPolicy S A // ΘPred x.1.1.1 x.1.1.2 x.1.2 ∧ IsOptPolicy 1 x.1.1.1 x.1.1.2 x.2},
        suboptInt 1 1 inst.1.1.1.1 inst.1.1.1.2 inst.1.1.2 μ₁ inst.1.2 hpi) ≤ 1 := by
  rcases hne with ⟨P₀, r₀, μ₀₀, π₀, hΘ₀, hopt₀⟩
  let hpi_c : TrajDataset S A 1 1 → FhHistoryPolicy S A :=
    fun _ _ _ ↦ PMF.pure (Classical.arbitrary A)
  let Θ := {x : ((FhTransition S A × (Traj S A 1 → ℝ)) × PMF (Traj S A 1)) ×
      FhHistoryPolicy S A // ΘPred x.1.1.1 x.1.1.2 x.1.2 ∧ IsOptPolicy 1 x.1.1.1 x.1.1.2 x.2}
  have hneΘ : Nonempty Θ := ⟨⟨(((P₀, r₀), μ₀₀), π₀), hΘ₀, hopt₀⟩⟩
  have hba (hpi) : BddAbove (Set.range fun inst : Θ ↦
      suboptInt 1 1 inst.1.1.1.1 inst.1.1.1.2 inst.1.1.2 μ₁ inst.1.2 hpi) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact (trajSubopt_integral_mem_Icc (hr _ _ _ i.2.1) i.2.2 hpi).2⟩
  have hbb : BddBelow (Set.range fun hpi ↦ ⨆ inst : Θ,
      suboptInt 1 1 inst.1.1.1.1 inst.1.1.1.2 inst.1.1.2 μ₁ inst.1.2 hpi) := ⟨0, by
    rintro _ ⟨hpi, rfl⟩; let i₀ : Θ := Classical.arbitrary Θ
    exact (trajSubopt_integral_mem_Icc (hr _ _ _ i₀.2.1) i₀.2.2 hpi).1.trans
      (le_ciSup (hba hpi) i₀)⟩
  refine ⟨⟨((P₀, r₀), μ₀₀), hΘ₀⟩, ⟨hpi_c, fun _ _ _ _ hθ ho ↦
      (trajSubopt_integral_mem_Icc (hr _ _ _ hθ) ho hpi_c).2⟩,
    ciInf_le_of_le hbb hpi_c (ciSup_le fun i ↦
      (trajSubopt_integral_mem_Icc (hr _ _ _ i.2.1) i.2.2 hpi_c).2)⟩

private lemma unclipped_counterexample_C {c : ℝ} (hc : 0 < c) :
    let C : ℝ := 1 + 2 / c + (2 / c) ^ 2
    1 < C ∧ (1 : ℝ) < c * min (C - 1) (Real.sqrt (C - 1)) := by
  intro C; have hc0 : 0 < 2 / c := by positivity
  have hlt1 : 2 / c < C - 1 := by dsimp [C]; nlinarith
  have hlt2 : 2 / c < Real.sqrt (C - 1) := by
    rw [← Real.sqrt_sq hc0.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [C]; linarith)
  have hc2 : c * (2 / c) = 2 := by field_simp [hc.ne']
  exact ⟨by dsimp [C]; nlinarith, by linarith [mul_lt_mul_of_pos_left (lt_min hlt1 hlt2) hc]⟩

/-- **Case 1 disproof of unclipped `thm:lower2`** (`known.tex:208-215`, `arXiv:2305.14816v2`):
for any constant `c > 0`, choosing `C = 1 + 2 / c + (2 / c) ^ 2` and `H = N = 1` ensures
`Θ_tr(C)` is nonempty while the minimax regret is at most `1 < c * min (C - 1) √((C - 1) / N)`. -/
theorem thm_lower2_unclipped_false {c : ℝ} (hc : 0 < c) :
    ∃ (C : ℝ) (H N : ℕ), 1 < C ∧ 1 ≤ H ∧ 1 ≤ N ∧
      ∀ {S : Type u} {A : Type v} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
        [MeasurableSpace S] [MeasurableSpace A] (μ₁ : PMF (Traj S A H)),
        ({x : (FhTransition S A × (Traj S A H → ℝ)) × PMF (Traj S A H) |
          InThetaTr C H x.1.1 x.1.2 x.2}).Nonempty ∧
        (∃ hpi : TrajDataset S A H N → FhHistoryPolicy S A,
          ∀ PStar rStar μ₀ πStar, InThetaTr C H PStar rStar μ₀ → IsOptPolicy H PStar rStar πStar →
            ∫ D, (fhTrajValue H rStar PStar πStar - fhTrajValue H rStar PStar (hpi D))
              ∂(trajDatasetMeasure μ₀ μ₁ Real.sigmoid
                (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩)
                rStar N) ≤ 1) ∧
        (⨅ hpi : TrajDataset S A H N → FhHistoryPolicy S A,
          ⨆ inst : {x : ((FhTransition S A × (Traj S A H → ℝ)) × PMF (Traj S A H)) ×
              FhHistoryPolicy S A //
            InThetaTr C H x.1.1.1 x.1.1.2 x.1.2 ∧ IsOptPolicy H x.1.1.1 x.1.1.2 x.2},
            ∫ D, (fhTrajValue H inst.1.1.1.2 inst.1.1.1.1 inst.1.2 -
                fhTrajValue H inst.1.1.1.2 inst.1.1.1.1 (hpi D))
              ∂(trajDatasetMeasure inst.1.1.2 μ₁ Real.sigmoid
                (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩)
                inst.1.1.1.2 N)) ≤ 1 ∧
        (1 : ℝ) < c * min (C - 1) (Real.sqrt ((C - 1) / (N : ℝ))) := by
  obtain ⟨hC1, h1lt⟩ := unclipped_counterexample_C hc; let C : ℝ := 1 + 2 / c + (2 / c) ^ 2
  refine ⟨C, 1, 1, hC1, le_rfl, le_rfl, fun {S} {A} _ _ _ _ _ _ μ₁ ↦ ?_⟩
  obtain ⟨P₀, r₀, μ₀₀, π₀, ho₀, hr₀, _, htr₀⟩ :=
    inThetaSt_and_inThetaTr_nonempty (S := S) (A := A) 1 hC1.le
  obtain ⟨hne, hconst, hmin⟩ := unclipped_minimax_le_one μ₁ (InThetaTr C 1)
    ⟨P₀, r₀, μ₀₀, π₀, ⟨hr₀, π₀, ho₀, htr₀⟩, ho₀⟩ (fun _ _ _ h ↦ h.1)
  exact ⟨hne, hconst, hmin, by simpa using h1lt⟩

/-- Non-vacuity witness instantiating `thm_lower2_unclipped_false` at `c = 1`, `C = 7`,
`H = N = 1` on concrete finite spaces `Fin 1` and `Fin 2`. -/
theorem exists_lower_unclipped_disproof_witness :
    ∃ (C : ℝ) (H N : ℕ) (μ₁ : PMF (Traj (Fin 1) (Fin 2) H)), 1 < C ∧ 1 ≤ H ∧ 1 ≤ N ∧
      ({x : (FhTransition (Fin 1) (Fin 2) × (Traj (Fin 1) (Fin 2) H → ℝ)) ×
          PMF (Traj (Fin 1) (Fin 2) H) | InThetaTr C H x.1.1 x.1.2 x.2}).Nonempty ∧
      (∃ hpi : TrajDataset (Fin 1) (Fin 2) H N → FhHistoryPolicy (Fin 1) (Fin 2),
        ∀ PStar rStar μ₀ πStar, InThetaTr C H PStar rStar μ₀ → IsOptPolicy H PStar rStar πStar →
          ∫ D, (fhTrajValue H rStar PStar πStar - fhTrajValue H rStar PStar (hpi D))
            ∂(trajDatasetMeasure μ₀ μ₁ Real.sigmoid
              (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩)
              rStar N) ≤ 1) ∧
      (1 : ℝ) < min (C - 1) (Real.sqrt ((C - 1) / (N : ℝ))) := by
  obtain ⟨C, H, N, hC, hH, hN, hfor⟩ := thm_lower2_unclipped_false (c := 1) zero_lt_one
  let μ₁ : PMF (Traj (Fin 1) (Fin 2) H) := PMF.pure (fun _ ↦ (0, 0))
  obtain ⟨hneTr, hconst, _, hlt⟩ := hfor (S := Fin 1) (A := Fin 2) μ₁
  exact ⟨C, H, N, μ₁, hC, hH, hN, hneTr, hconst, by simpa using hlt⟩

end UnclippedDisproofs

/-! ### 5. Per-Step Additive Reward Lower Bound (`thm:lower`, `arXiv:2305.14816v2`) -/

section PerStepAdditiveLowerBound

private lemma fhPrefixPMF_stay_support {S : Type u} {A : Type v} (ρ₀ : PMF S)
    (π : FhHistoryPolicy S A) : ∀ (t : ℕ) (h : FhHistory S A t),
    h ∈ (fhPrefixPMF (stayTransition ρ₀) π t).support → ∀ i : Fin t, (h.1 i).1 = h.2
  | 0, _, _, i => Fin.elim0 i
  | t + 1, _, hh', i => by
    rw [fhPrefixPMF_succ, PMF.mem_support_bind_iff] at hh'; rcases hh' with ⟨h, hh, hrem⟩
    rw [PMF.mem_support_bind_iff] at hrem; rcases hrem with ⟨a, _, ha⟩
    dsimp only [stayTransition] at ha; rw [PMF.pure_map, PMF.mem_support_pure_iff] at ha; subst ha
    exact Fin.lastCases (by simp) (fun j ↦ by
      simpa [Fin.snoc_castSucc] using fhPrefixPMF_stay_support ρ₀ π t h hh j) i

private lemma fhTrajPMF_stay_support {S : Type u} {A : Type v} {m : ℕ} (ρ₀ : PMF S)
    (π : FhHistoryPolicy S A) {τ : Traj S A (m + 1)}
    (hτ : τ ∈ (fhTrajPMF (m + 1) (stayTransition ρ₀) π).support) :
    ∀ i : Fin (m + 1), (τ i).1 = (τ 0).1 := by
  rw [fhTrajPMF_succ, PMF.mem_support_bind_iff] at hτ; rcases hτ with ⟨h, hh, ha⟩
  rw [PMF.mem_support_map_iff] at ha; rcases ha with ⟨a, _, rfl⟩
  have hc : ∀ i : Fin (m + 1), ((Fin.snoc h.1 (h.2, a) : Traj S A (m + 1)) i).1 = h.2 :=
    Fin.lastCases (by simp) fun j ↦ by
      simpa [Fin.snoc_castSucc] using fhPrefixPMF_stay_support ρ₀ π m h hh j
  intro i; rw [hc i, hc 0]

private lemma pmf_apply_le_map_apply {α β : Type*} (μ : PMF α) (f : α → β) (x : α) :
    μ x ≤ (μ.map f) (f x) := by
  classical
  rw [PMF.map_apply]; exact (le_tsum (fun a ↦ if f x = f a then μ a else 0) x).trans_eq' (by simp)

private lemma sum_fin_add_two {k : ℕ} (f : Fin (k + 2) → ℝ)
    (hpre : ∀ i : Fin k, f i.castSucc.castSucc = 0) :
    ∑ i : Fin (k + 2), f i = f ⟨k, by omega⟩ + f ⟨k + 1, by omega⟩ := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ ↦ hpre i, zero_add]
  rfl

private lemma fhTrajValue_add {S : Type u} {A : Type v} [Fintype S] [Fintype A] (H : ℕ)
    (r₁ r₂ : Traj S A H → ℝ) (P : FhTransition S A) (π : FhHistoryPolicy S A) :
    fhTrajValue H r₁ P π + fhTrajValue H r₂ P π = fhTrajValue H (fun τ ↦ r₁ τ + r₂ τ) P π := by
  simp only [fhTrajValue_def, ← Finset.sum_add_distrib, ← mul_add]

private lemma fhTrajValue_stay_le_of_support {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    {m : ℕ} (ρ₀ : PMF S) (π : FhHistoryPolicy S A) {r₁ r₂ : Traj S A (m + 1) → ℝ}
    (hle : ∀ τ, (∀ i : Fin (m + 1), (τ i).1 = (τ 0).1) → r₁ τ ≤ r₂ τ) :
    fhTrajValue (m + 1) r₁ (stayTransition ρ₀) π ≤
      fhTrajValue (m + 1) r₂ (stayTransition ρ₀) π := by
  rw [fhTrajValue_def, fhTrajValue_def]; refine Finset.sum_le_sum fun τ _ ↦ ?_
  by_cases hmem : τ ∈ (fhTrajPMF (m + 1) (stayTransition ρ₀) π).support
  · exact mul_le_mul_of_nonneg_left (hle τ (fhTrajPMF_stay_support ρ₀ π hmem)) ENNReal.toReal_nonneg
  · rw [PMF.mem_support_iff, not_not] at hmem; rw [hmem, ENNReal.toReal_zero, zero_mul, zero_mul]

private lemma fhTrajValue_stay_init_fn {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    {m : ℕ} (ρ₀ : PMF S) (π : FhHistoryPolicy S A) (f : S → ℝ) :
    fhTrajValue (m + 1) (fun τ ↦ f (τ 0).1) (stayTransition ρ₀) π =
      ∑ s : S, (ρ₀ s).toReal * f s := by
  classical
  rw [fhTrajValue_def, ← Finset.sum_fiberwise Finset.univ (fun τ : Traj S A (m + 1) ↦ (τ 0).1)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hvis : ∑ τ ∈ Finset.univ.filter (fun τ : Traj S A (m + 1) ↦ (τ 0).1 = s),
      (fhTrajPMF (m + 1) (stayTransition ρ₀) π τ).toReal =
      (fhStateVisitationPMF (m + 1) (stayTransition ρ₀) π 0 s).toReal := by
    rw [fhStateVisitationPMF_def, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun τ _ ↦ by
        split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top], Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases h : (τ 0).1 = s <;> [simp [h]; simp [h, Ne.symm h]]
  rw [show (∑ τ ∈ Finset.univ.filter (fun τ : Traj S A (m + 1) ↦ (τ 0).1 = s),
      (fhTrajPMF (m + 1) (stayTransition ρ₀) π τ).toReal * f (τ 0).1) =
      (∑ τ ∈ Finset.univ.filter (fun τ : Traj S A (m + 1) ↦ (τ 0).1 = s),
        (fhTrajPMF (m + 1) (stayTransition ρ₀) π τ).toReal) * f s from by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2],
    hvis, fhStateVisitationPMF_stay]

private lemma fhTrajValue_stay_det {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    {m : ℕ} (ρ₀ : PMF S) (π : FhDetMarkovPolicy S A) (r : Traj S A (m + 1) → ℝ) :
    fhTrajValue (m + 1) r (stayTransition ρ₀) π.toHistoryPolicy =
      ∑ s : S, (ρ₀ s).toReal * r (fun i ↦ (s, π i.1 s)) := by
  classical
  rw [fhTrajValue_def]
  have hterm : ∀ τ : Traj S A (m + 1),
      (fhTrajPMF (m + 1) (stayTransition ρ₀) π.toHistoryPolicy τ).toReal * r τ = ∑ s : S,
      if τ = (fun i ↦ (s, π i.1 s)) then (ρ₀ s).toReal * r (fun i ↦ (s, π i.1 s)) else 0 :=
    fun τ ↦ by
      rw [fhTrajPMF_stay_det]; by_cases hdet : ∀ i : Fin (m + 1), τ i = ((τ 0).1, π i.1 (τ 0).1)
      · have hτ : τ = fun i ↦ ((τ 0).1, π i.1 (τ 0).1) := funext hdet
        rw [Finset.sum_eq_single (τ 0).1 (fun s _ hs ↦ ite_eq_right_iff.mpr fun heq ↦
          absurd (congrArg (fun f ↦ (f 0).1) heq.symm) hs)
          (fun hm ↦ absurd (Finset.mem_univ _) hm),
          ite_eq_left_iff.mpr fun h ↦ absurd hτ h, ite_eq_left_iff.mpr fun h ↦ absurd hdet h, ← hτ]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdet, ENNReal.toReal_zero, zero_mul]
        exact (Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun heq ↦
          absurd (fun i ↦ by rw [heq]) hdet).symm
  simp_rw [hterm]; rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_twoPointPMF_mul {α : Type*} [Fintype α] {x y : α} (hxy : x ≠ y)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : α → ℝ) :
    ∑ z : α, (twoPointPMF x y p hp z).toReal * f z = p * f x + (1 - p) * f y := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {x, y}) (fun z _ hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    rw [twoPointPMF_apply_of_ne hz.1 hz.2 hp, ENNReal.toReal_zero, zero_mul]),
    Finset.sum_insert (Finset.notMem_singleton.mpr hxy), Finset.sum_singleton,
    twoPointPMF_apply_eq_left hxy hp, twoPointPMF_apply_eq_right hxy hp,
    ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

private lemma stepConc_stay_twoPoint_le {S : Type u} {A : Type v} {H : ℕ} {C : ℝ}
    (ρ₀ : PMF S) (μ₀ : PMF (Traj S A H)) (π : FhDetMarkovPolicy S A)
    (hbound : ∀ (h : Fin H) (s : S), ρ₀ s ≠ 0 →
      ∃ p : ℝ≥0∞, ρ₀ s ≤ p * ENNReal.ofReal C ∧ p ≤ (μ₀.map (fun τ ↦ τ h)) (s, π h.1 s)) :
    stepConc H (stayTransition ρ₀) π.toHistoryPolicy μ₀ ≤ ENNReal.ofReal C := by
  classical
  rw [stepConc_def]; refine iSup_le fun h ↦ iSup_le fun ⟨s, a⟩ ↦ ?_
  rw [FhDetMarkovPolicy.toHistoryPolicy_def, fhVisitationPMF_stay_markov]; by_cases hρ : ρ₀ s = 0
  · simp [hρ]
  · by_cases ha : a = π h.1 s
    · obtain ⟨p, hleC, hleμ⟩ := hbound h s hρ; refine ENNReal.div_le_of_le_mul' ?_
      calc ρ₀ s * π.toMarkovPolicy h.1 s a ≤ ρ₀ s * 1 :=
            mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
        _ ≤ p * ENNReal.ofReal C := (mul_one (ρ₀ s)).symm ▸ hleC
        _ ≤ (μ₀.map (fun τ ↦ τ h)) (s, a) * ENNReal.ofReal C :=
            mul_le_mul_of_nonneg_right (ha ▸ hleμ) zero_le
    · simp [FhDetMarkovPolicy.toMarkovPolicy_apply, ha]

private lemma trajDatasetMeasure_eq_of_eq_on_support {S : Type u} {A : Type v}
    [MeasurableSpace S] [MeasurableSpace A] {H N : ℕ} (μ₀ μ₁ : PMF (Traj S A H))
    (Φ : ℝ → ℝ) (hΦ : ∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) {r₁ r₂ : Traj S A H → ℝ}
    (hr₀ : ∀ τ, μ₀ τ ≠ 0 → r₁ τ = r₂ τ) (hr₁ : ∀ τ, μ₁ τ ≠ 0 → r₁ τ = r₂ τ) :
    trajDatasetMeasure μ₀ μ₁ Φ hΦ r₁ N = trajDatasetMeasure μ₀ μ₁ Φ hΦ r₂ N := by
  have hsamp : trajSamplePMF μ₀ μ₁ Φ hΦ r₁ = trajSamplePMF μ₀ μ₁ Φ hΦ r₂ := by
    ext z; rw [trajSamplePMF_apply, trajSamplePMF_apply]
    by_cases h0 : μ₀ z.1.1 = 0
    · simp [h0]
    · by_cases h1 : μ₁ z.1.2 = 0
      · simp [h1]
      · have hx : r₁ z.1.2 - r₁ z.1.1 = r₂ z.1.2 - r₂ z.1.1 := by rw [hr₀ _ h0, hr₁ _ h1]
        rw [prefPMF_def, prefPMF_def]; simp_rw [hx]
  simp only [trajDatasetMeasure_def, hsamp]

private lemma stay_equalMeasure_twoPoint_concl {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
    [MeasurableSingletonClass A] {C Δ : ℝ} {H N : ℕ} (PStar : FhTransition S A)
    (μ₀ : PMF (Traj S A H)) (rStep₁ rStep₂ : ℕ → S → A → ℝ) (π₁ π₂ : FhHistoryPolicy S A)
    (hrs1 : ∀ h s a, 0 ≤ rStep₁ h s a) (hrs2 : ∀ h s a, 0 ≤ rStep₂ h s a)
    (hr₁ : ∀ τ, fhAdditiveReward H rStep₁ τ ∈ Set.Icc (0 : ℝ) 1)
    (hr₂ : ∀ τ, fhAdditiveReward H rStep₂ τ ∈ Set.Icc (0 : ℝ) 1)
    (hr_eq : ∀ τ, μ₀ τ ≠ 0 → fhAdditiveReward H rStep₁ τ = fhAdditiveReward H rStep₂ τ)
    (ho₁ : IsOptPolicy H PStar (fhAdditiveReward H rStep₁) π₁)
    (ho₂ : IsOptPolicy H PStar (fhAdditiveReward H rStep₂) π₂)
    (hc₁ : stepConc H PStar π₁ μ₀ ≤ ENNReal.ofReal C)
    (hc₂ : stepConc H PStar π₂ μ₀ ≤ ENNReal.ofReal C)
    (hsum : ∀ π : FhHistoryPolicy S A, Δ ≤
      (fhTrajValue H (fhAdditiveReward H rStep₁) PStar π₁ -
        fhTrajValue H (fhAdditiveReward H rStep₁) PStar π) +
      (fhTrajValue H (fhAdditiveReward H rStep₂) PStar π₂ -
        fhTrajValue H (fhAdditiveReward H rStep₂) PStar π)) :
    ({x : (FhTransition S A × (Traj S A H → ℝ)) × PMF (Traj S A H) |
      InThetaStBar C H x.1.1 x.1.2 x.2}).Nonempty ∧
    (∀ hpi : TrajDataset S A H N → FhHistoryPolicy S A,
      ∃ PStar' rStep μ₀' πStar, (∀ h s a, 0 ≤ rStep h s a) ∧
        InThetaStBar C H PStar' (fhAdditiveReward H rStep) μ₀' ∧
        IsOptPolicy H PStar' (fhAdditiveReward H rStep) πStar ∧
        stepConc H PStar' πStar μ₀' ≤ ENNReal.ofReal C ∧
        Δ / 2 ≤ suboptInt H N PStar' (fhAdditiveReward H rStep) μ₀' μ₀ πStar hpi) ∧
    Δ / 2 ≤ ⨅ hpi : TrajDataset S A H N → FhHistoryPolicy S A,
      ⨆ inst : {x : ((FhTransition S A × (Traj S A H → ℝ)) × PMF (Traj S A H)) ×
          FhHistoryPolicy S A //
        InThetaStBar C H x.1.1.1 x.1.1.2 x.1.2 ∧ IsOptPolicy H x.1.1.1 x.1.1.2 x.2},
        suboptInt H N inst.1.1.1.1 inst.1.1.1.2 inst.1.1.2 μ₀ inst.1.2 hpi := by
  have : Nonempty (TrajDataset S A H N → FhHistoryPolicy S A) := ⟨fun _ ↦ π₁⟩
  let r₁ := fhAdditiveReward H rStep₁; let r₂ := fhAdditiveReward H rStep₂
  have hθ₁ : InThetaStBar C H PStar r₁ μ₀ := ⟨⟨rStep₁, rfl⟩, hr₁, π₁, ho₁, hc₁⟩
  have hθ₂ : InThetaStBar C H PStar r₂ μ₀ := ⟨⟨rStep₂, rfl⟩, hr₂, π₂, ho₂, hc₂⟩
  let P₁m := trajDatasetMeasure μ₀ μ₀ Real.sigmoid sigmoid_mem_Icc r₁ N
  let P₂m := trajDatasetMeasure μ₀ μ₀ Real.sigmoid sigmoid_mem_Icc r₂ N
  have hP_eq : P₁m = P₂m :=
    trajDatasetMeasure_eq_of_eq_on_support μ₀ μ₀ Real.sigmoid sigmoid_mem_Icc hr_eq hr_eq
  have hfor : ∀ hpi : TrajDataset S A H N → FhHistoryPolicy S A,
      ∃ PStar' rStep μ₀' πStar, (∀ h s a, 0 ≤ rStep h s a) ∧
        InThetaStBar C H PStar' (fhAdditiveReward H rStep) μ₀' ∧
        IsOptPolicy H PStar' (fhAdditiveReward H rStep) πStar ∧
        stepConc H PStar' πStar μ₀' ≤ ENNReal.ofReal C ∧
        Δ / 2 ≤ suboptInt H N PStar' (fhAdditiveReward H rStep) μ₀' μ₀ πStar hpi := fun hpi ↦ by
    let L₁ (D) := fhTrajValue H r₁ PStar π₁ - fhTrajValue H r₁ PStar (hpi D)
    let L₂ (D) := fhTrajValue H r₂ PStar π₂ - fhTrajValue H r₂ PStar (hpi D)
    have hΔ_le : Δ ≤ (∫ D, L₁ D ∂P₁m) + (∫ D, L₂ D ∂P₂m) := by
      rw [← hP_eq, ← integral_add Integrable.of_finite Integrable.of_finite]
      calc Δ = ∫ _ : TrajDataset S A H N, Δ ∂P₁m := by rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ D, (L₁ D + L₂ D) ∂P₁m := integral_mono (integrable_const Δ)
          (Integrable.of_finite.add Integrable.of_finite) fun D ↦ hsum (hpi D)
    rcases le_max_iff.mp (show Δ / 2 ≤ max (∫ D, L₁ D ∂P₁m) (∫ D, L₂ D ∂P₂m) by
        linarith [le_max_left (∫ D, L₁ D ∂P₁m) (∫ D, L₂ D ∂P₂m),
          le_max_right (∫ D, L₁ D ∂P₁m) (∫ D, L₂ D ∂P₂m)]) with h1 | h2
    · exact ⟨PStar, rStep₁, μ₀, π₁, hrs1, hθ₁, ho₁, hc₁, h1⟩
    · exact ⟨PStar, rStep₂, μ₀, π₂, hrs2, hθ₂, ho₂, hc₂, h2⟩
  refine ⟨⟨((PStar, r₁), μ₀), hθ₁⟩, hfor, le_ciInf fun hpi ↦ ?_⟩
  obtain ⟨P, rStep, μ, π, _, hθ, ho, _, hl⟩ := hfor hpi
  refine hl.trans (le_ciSup (f := fun inst : {x : ((FhTransition S A × (Traj S A H → ℝ)) ×
      PMF (Traj S A H)) × FhHistoryPolicy S A //
      InThetaStBar C H x.1.1.1 x.1.1.2 x.1.2 ∧ IsOptPolicy H x.1.1.1 x.1.1.2 x.2} ↦
      suboptInt H N inst.1.1.1.1 inst.1.1.1.2 inst.1.1.2 μ₀ inst.1.2 hpi)
    ⟨1, by rintro _ ⟨i, rfl⟩
           exact (trajSubopt_integral_mem_Icc (inThetaSt_of_inThetaStBar i.2.1).1 i.2.2 hpi).2⟩
    ⟨(((P, fhAdditiveReward H rStep), μ), π), hθ, ho⟩)

/-- **Theorem 2 (`thm:lower`, `arXiv:2305.14816v2`)**: for any finite state/action spaces with
`2 ≤ |S|`, `2 ≤ |A|`, any `C > 1`, and horizon `H ≥ 2`, there exists a reference distribution
`μ₁` on trajectories such that `Θ̄_st(C)` (additive per-step rewards in `[0, 1]` with
`C_st ≤ C`) is nonempty and the minimax suboptimality is bounded below by
`(1 / 2) * min (C - 1) 1` (`known.tex:188-196`, `proof_lower.tex:406-490`, scaling step rewards
by `1 / 2`). -/
theorem thm_lower {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (hS : 2 ≤ Fintype.card S) (hA : 2 ≤ Fintype.card A)
    {C : ℝ} (hC : 1 < C) {H N : ℕ} (hH : 2 ≤ H) :
    ∃ μ₁ : PMF (Traj S A H),
      ({x : (FhTransition S A × (Traj S A H → ℝ)) × PMF (Traj S A H) |
        InThetaStBar C H x.1.1 x.1.2 x.2}).Nonempty ∧
      (∀ hpi : TrajDataset S A H N → FhHistoryPolicy S A,
        ∃ (PStar : FhTransition S A) (rStep : ℕ → S → A → ℝ) (μ₀ : PMF (Traj S A H))
          (πStar : FhHistoryPolicy S A),
          (∀ h s a, 0 ≤ rStep h s a) ∧
          InThetaStBar C H PStar (fhAdditiveReward H rStep) μ₀ ∧
          IsOptPolicy H PStar (fhAdditiveReward H rStep) πStar ∧
          stepConc H PStar πStar μ₀ ≤ ENNReal.ofReal C ∧
          (1 / 2 : ℝ) * min (C - 1) 1 ≤
            ∫ D, (fhTrajValue H (fhAdditiveReward H rStep) PStar πStar -
                fhTrajValue H (fhAdditiveReward H rStep) PStar (hpi D))
              ∂(trajDatasetMeasure μ₀ μ₁ Real.sigmoid
                (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩)
                (fhAdditiveReward H rStep) N)) ∧
      (1 / 2 : ℝ) * min (C - 1) 1 ≤
        ⨅ hpi : TrajDataset S A H N → FhHistoryPolicy S A,
          ⨆ inst : {x : ((FhTransition S A × (Traj S A H → ℝ)) × PMF (Traj S A H)) ×
              FhHistoryPolicy S A //
            InThetaStBar C H x.1.1.1 x.1.1.2 x.1.2 ∧ IsOptPolicy H x.1.1.1 x.1.1.2 x.2},
            ∫ D, (fhTrajValue H inst.1.1.1.2 inst.1.1.1.1 inst.1.2 -
                fhTrajValue H inst.1.1.1.2 inst.1.1.1.1 (hpi D))
              ∂(trajDatasetMeasure inst.1.1.2 μ₁ Real.sigmoid
                (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩)
                inst.1.1.1.2 N) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hH; have hC0 : 0 < C := lt_trans zero_lt_one hC
  obtain ⟨s₁, s₂, hs_ne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card S)
  obtain ⟨a₁, a₂, ha_ne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card A)
  let τ₁ : Traj S A (k + 2) := fun h ↦ (s₁, if h.1 = k then a₂ else a₁)
  let τ₂ : Traj S A (k + 2) := fun h ↦ (s₁, if h.1 = k + 1 then a₂ else a₁)
  let τ₃ : Traj S A (k + 2) := fun _ ↦ (s₂, a₁)
  have h12 : τ₁ ≠ τ₂ := fun h ↦ ha_ne.symm <| by
    have h' := congrArg (fun f ↦ (f ⟨k, by omega⟩).2) h
    simpa [τ₁, τ₂, show k ≠ k + 1 by omega] using h'
  have h13 : τ₁ ≠ τ₃ := fun h ↦ hs_ne (by simpa [τ₁, τ₃] using congrArg (fun f ↦ (f 0).1) h)
  have h23 : τ₂ ≠ τ₃ := fun h ↦ hs_ne (by simpa [τ₂, τ₃] using congrArg (fun f ↦ (f 0).1) h)
  let π₁ : FhDetMarkovPolicy S A := fun _ _ ↦ a₁
  let π₂ : FhDetMarkovPolicy S A := fun t s ↦ if s = s₁ ∧ (t = k ∨ t = k + 1) then a₂ else a₁
  let rStep (a0 : A) : ℕ → S → A → ℝ := fun h s a ↦
    if s = s₁ then (if (h = k ∨ h = k + 1) ∧ a = a0 then 1 / 2 else 0)
    else if s = s₂ then (if h = k + 1 ∧ a = a₁ then 1 / 2 else 0) else 0
  let rStep₁ := rStep a₁; let rStep₂ := rStep a₂
  let r₁ := fhAdditiveReward (k + 2) rStep₁; let r₂ := fhAdditiveReward (k + 2) rStep₂
  have hrs (a0) : ∀ h s a, 0 ≤ rStep a0 h s a :=
    fun _ _ _ ↦ by dsimp [rStep]; split_ifs <;> norm_num
  have hr_eq (a0) (τ) : fhAdditiveReward (k + 2) (rStep a0) τ =
      rStep a0 k (τ ⟨k, by omega⟩).1 (τ ⟨k, by omega⟩).2 +
      rStep a0 (k + 1) (τ ⟨k + 1, by omega⟩).1 (τ ⟨k + 1, by omega⟩).2 := by
    rw [fhAdditiveReward_apply]; exact sum_fin_add_two _ fun i ↦ by
      have hi : (i.castSucc.castSucc : ℕ) < k := i.isLt
      dsimp only [rStep]; split_ifs <;> first | rfl | omega
  have hr_bnds (a0) (τ) : fhAdditiveReward (k + 2) (rStep a0) τ ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hr_eq]; dsimp only [rStep]; constructor <;> split_ifs <;> norm_num
  have hr_t1 : r₁ τ₁ = r₂ τ₁ := by
    dsimp only [r₁, r₂, rStep₁, rStep₂]; rw [hr_eq, hr_eq]; dsimp only [rStep, τ₁]; simp [ha_ne,
      ha_ne.symm]
  have hr_t2 : r₁ τ₂ = r₂ τ₂ := by
    dsimp only [r₁, r₂, rStep₁, rStep₂]; rw [hr_eq, hr_eq]; dsimp only [rStep, τ₂]; simp [ha_ne,
      ha_ne.symm]
  have hr_t3 : r₁ τ₃ = r₂ τ₃ := by
    dsimp only [r₁, r₂, rStep₁, rStep₂]; rw [hr_eq, hr_eq]; dsimp only [rStep,
      τ₃]; simp [hs_ne.symm]
  let g : S → ℝ := fun s ↦ if s = s₁ then 1 else if s = s₂ then 1 / 2 else 0
  have hconst_bnds (τ) (hc : ∀ i : Fin (k + 2), (τ i).1 = (τ 0).1) :
      r₁ τ + r₂ τ ≤ 1 ∧ r₁ τ ≤ g (τ 0).1 ∧ r₂ τ ≤ g (τ 0).1 := by
    dsimp only [r₁, r₂, rStep₁, rStep₂]; rw [hr_eq, hr_eq, hc ⟨k, by omega⟩, hc ⟨k + 1, by omega⟩]
    dsimp only [rStep, g]; by_cases hs1 : (τ 0).1 = s₁
    · simp only [hs1, ↓reduceIte, true_and, or_true, true_or]
      have hpt (a : A) : (if a = a₁ then (1 / 2 : ℝ) else 0) + (if a =
        a₂ then 1 / 2 else 0) ≤ 1 / 2 := by
        split_ifs with ha1 ha2
        · exact absurd (ha1.symm.trans ha2) ha_ne
        all_goals norm_num
      exact ⟨by linarith [hpt (τ ⟨k, by omega⟩).2, hpt (τ ⟨k + 1, by omega⟩).2],
        by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩
    · by_cases hs2 : (τ 0).1 = s₂
      · simp only [hs2, hs_ne.symm, ↓reduceIte, Nat.ne_of_lt (Nat.lt_succ_self k), false_and]
        exact ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩
      · simp [hs1, hs2]
  have hsum_ub (ρ₀ : PMF S) (π : FhHistoryPolicy S A) :
      fhTrajValue (k + 2) r₁ (stayTransition ρ₀) π + fhTrajValue (k + 2) r₂ (stayTransition ρ₀) π ≤
        1 := by
    rw [fhTrajValue_add]; exact (fhTrajValue_stay_le_of_support ρ₀ π fun τ hc ↦
      (hconst_bnds τ hc).1).trans_eq (fhTrajValue_const _ _ _ _)
  have hcov1 (h : Fin (k + 2)) : (s₁, π₁ h.1 s₁) = τ₁ h ∨ (s₁, π₁ h.1 s₁) = τ₂ h := by
    by_cases hk : h.1 = k <;> [exact Or.inr (by simp [π₁, τ₂, show h.1 ≠ k + 1 by omega]);
      exact Or.inl (by simp [π₁, τ₁, hk])]
  have hcov2 (h : Fin (k + 2)) : (s₁, π₂ h.1 s₁) = τ₁ h ∨ (s₁, π₂ h.1 s₁) = τ₂ h := by
    by_cases hk : h.1 = k
    · exact Or.inl (by simp [π₂, τ₁, hk])
    · by_cases hk1 : h.1 = k + 1 <;> [exact Or.inr (by simp [π₂, τ₂, hk1]);
        exact Or.inl (by simp [π₂, τ₁, hk, hk1])]
  by_cases hC2 : 2 ≤ C
  · have hp : 1 / C ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hC0).mpr hC.le⟩
    let ρ₀ : PMF S := PMF.pure s₁; let PStar : FhTransition S A := stayTransition ρ₀
    let μ₀ : PMF (Traj S A (k + 2)) := twoPointPMF τ₁ τ₂ (1 / C) hp
    have hr_eq' (τ) (hμ : μ₀ τ ≠ 0) : r₁ τ = r₂ τ := by
      have hm : τ = τ₁ ∨ τ = τ₂ := by
        by_contra hn; push Not at hn; exact hμ (twoPointPMF_apply_of_ne hn.1 hn.2 hp)
      rcases hm with rfl | rfl <;> [exact hr_t1; exact hr_t2]
    have hv1 : fhTrajValue (k + 2) r₁ PStar π₁.toHistoryPolicy = 1 := by
      rw [fhTrajValue_stay_det, Finset.sum_eq_single s₁ (fun s _ hs ↦ by simp [ρ₀, hs])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      dsimp only [r₁, rStep₁]; rw [hr_eq]; dsimp only [ρ₀, π₁, rStep]; simp; norm_num
    have hv2 : fhTrajValue (k + 2) r₂ PStar π₂.toHistoryPolicy = 1 := by
      rw [fhTrajValue_stay_det, Finset.sum_eq_single s₁ (fun s _ hs ↦ by simp [ρ₀, hs])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      dsimp only [r₂, rStep₂]; rw [hr_eq]; dsimp only [ρ₀, π₂, rStep]; simp; norm_num
    have hμ_lb : ∀ τ, τ = τ₁ ∨ τ = τ₂ → ENNReal.ofReal (1 / C) ≤ μ₀ τ := by
      rintro τ (rfl | rfl)
      · rw [twoPointPMF_apply_eq_left h12 hp]
      · rw [twoPointPMF_apply_eq_right h12 hp]
        have h12C : 1 / C ≤ 1 / 2 :=
          (div_le_div_iff₀ hC0 (by norm_num)).mpr (by linarith only [hC2])
        exact ENNReal.ofReal_le_ofReal
          (le_sub_iff_add_le.mpr ((add_le_add h12C h12C).trans_eq (by norm_num)))
    have hconc (π : FhDetMarkovPolicy S A)
        (hcv : ∀ h : Fin (k + 2), (s₁, π h.1 s₁) = τ₁ h ∨ (s₁, π h.1 s₁) = τ₂ h) :
        stepConc (k + 2) PStar π.toHistoryPolicy μ₀ ≤ ENNReal.ofReal C :=
      stepConc_stay_twoPoint_le ρ₀ μ₀ π fun h s hρ ↦ by
        have hs : s = s₁ := by by_contra hn; exact hρ (PMF.pure_apply_of_ne s₁ s hn)
        subst hs; refine ⟨ENNReal.ofReal (1 / C), ?_, ?_⟩
        · rw [← ENNReal.ofReal_mul hp.1, one_div_mul_cancel hC0.ne', ENNReal.ofReal_one]; simp [ρ₀]
        · rcases hcv h with heq | heq
          · exact (hμ_lb τ₁ (Or.inl rfl)).trans (heq ▸ pmf_apply_le_map_apply μ₀ _ τ₁)
          · exact (hμ_lb τ₂ (Or.inr rfl)).trans (heq ▸ pmf_apply_le_map_apply μ₀ _ τ₂)
    obtain ⟨hne, hfor, hmin⟩ := stay_equalMeasure_twoPoint_concl (Δ := 1) PStar μ₀ rStep₁ rStep₂
      π₁.toHistoryPolicy π₂.toHistoryPolicy (hrs a₁) (hrs a₂) (hr_bnds a₁) (hr_bnds a₂) hr_eq'
      (fun π ↦ (fhTrajValue_le_const (k + 2) (fun τ ↦ (hr_bnds a₁ τ).2) PStar π).trans_eq hv1.symm)
      (fun π ↦ (fhTrajValue_le_const (k + 2) (fun τ ↦ (hr_bnds a₂ τ).2) PStar π).trans_eq hv2.symm)
      (hconc π₁ hcov1) (hconc π₂ hcov2) fun π ↦ by rw [hv1, hv2]; linarith only [hsum_ub ρ₀ π]
    rw [show (1 / 2 : ℝ) * min (C - 1) 1 = (1 : ℝ) / 2 by
      rw [min_eq_right (by linarith only [hC2])]; ring]
    exact ⟨μ₀, hne, hfor, hmin⟩
  · have hC2 : C < 2 := lt_of_not_ge hC2; have hρ : C - 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith⟩
    have hμs : 2 * (C - 1) / C ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hC0).mpr (by linarith)⟩
    let ρ₀ : PMF S := twoPointPMF s₁ s₂ (C - 1) hρ; let PStar : FhTransition S A :=
      stayTransition ρ₀
    let μ₀ : PMF (Traj S A (k + 2)) := threePointPMF τ₁ τ₂ τ₃ (2 * (C - 1) / C) hμs
    have hμ₁ : μ₀ τ₁ = ENNReal.ofReal ((C - 1) / C) :=
      (threePointPMF_left h12 h13 hμs).trans (by congr 1; ring)
    have hμ₂ : μ₀ τ₂ = ENNReal.ofReal ((C - 1) / C) :=
      (threePointPMF_mid h12 h23 hμs).trans (by congr 1; ring)
    have hμ₃ : μ₀ τ₃ = ENNReal.ofReal ((2 - C) / C) :=
      (threePointPMF_right h13 h23 hμs).trans (by congr 1; field_simp [hC0.ne']; ring)
    have hr_eq' (τ) (hμ : μ₀ τ ≠ 0) : r₁ τ = r₂ τ := by
      have hm : τ = τ₁ ∨ τ = τ₂ ∨ τ = τ₃ := by
        by_contra hn; push Not at hn; exact hμ (threePointPMF_of_ne hn.1 hn.2.1 hn.2.2 hμs)
      rcases hm with rfl | rfl | rfl <;> [exact hr_t1; exact hr_t2; exact hr_t3]
    have hg_val (π : FhHistoryPolicy S A) : fhTrajValue (k + 2) (fun τ ↦ g (τ 0).1) PStar π =
      C / 2 := by
      rw [fhTrajValue_stay_init_fn, sum_twoPointPMF_mul hs_ne hρ g]; dsimp only [g]
      simp only [↓reduceIte, hs_ne.symm]; ring
    have hv1 : fhTrajValue (k + 2) r₁ PStar π₁.toHistoryPolicy = C / 2 := by
      rw [fhTrajValue_stay_det, sum_twoPointPMF_mul hs_ne hρ]; dsimp only [r₁, rStep₁]
      rw [hr_eq, hr_eq]; dsimp only [rStep, π₁]; simp [hs_ne.symm]; ring
    have hv2 : fhTrajValue (k + 2) r₂ PStar π₂.toHistoryPolicy = C / 2 := by
      rw [fhTrajValue_stay_det, sum_twoPointPMF_mul hs_ne hρ]; dsimp only [r₂, rStep₂]
      rw [hr_eq, hr_eq]; dsimp only [rStep, π₂]; simp [hs_ne.symm]; ring
    have hconc (π : FhDetMarkovPolicy S A) (hπ2 : ∀ h : Fin (k + 2), π h.1 s₂ = a₁)
        (hcv : ∀ h : Fin (k + 2), (s₁, π h.1 s₁) = τ₁ h ∨ (s₁, π h.1 s₁) = τ₂ h) :
        stepConc (k + 2) PStar π.toHistoryPolicy μ₀ ≤ ENNReal.ofReal C :=
      stepConc_stay_twoPoint_le ρ₀ μ₀ π fun h s hρs ↦ by
        have hs12 : s = s₁ ∨ s = s₂ := by
          by_contra hn; push Not at hn; exact hρs (twoPointPMF_apply_of_ne hn.1 hn.2 hρ)
        rcases hs12 with rfl | rfl
        · refine ⟨ENNReal.ofReal ((C - 1) / C), by rw [twoPointPMF_apply_eq_left hs_ne hρ,
            ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hC0.ne'], ?_⟩
          rcases hcv h with heq | heq
          · exact hμ₁ ▸ (heq ▸ pmf_apply_le_map_apply μ₀ _ τ₁)
          · exact hμ₂ ▸ (heq ▸ pmf_apply_le_map_apply μ₀ _ τ₂)
        · refine ⟨ENNReal.ofReal ((2 - C) / C), by
            rw [twoPointPMF_apply_eq_right hs_ne hρ, ← ENNReal.ofReal_mul (by positivity),
              div_mul_cancel₀ _ hC0.ne']
            exact ENNReal.ofReal_le_ofReal (by linarith only),
            by rw [hπ2 h]; exact hμ₃ ▸ pmf_apply_le_map_apply μ₀ _ τ₃⟩
    obtain ⟨hne, hfor, hmin⟩ := stay_equalMeasure_twoPoint_concl (Δ := C - 1) PStar μ₀
      rStep₁ rStep₂ π₁.toHistoryPolicy π₂.toHistoryPolicy (hrs a₁) (hrs a₂) (hr_bnds a₁)
      (hr_bnds a₂) hr_eq'
      (fun π ↦ (fhTrajValue_stay_le_of_support ρ₀ π fun τ hc ↦ (hconst_bnds τ hc).2.1).trans_eq
        ((hg_val π).trans hv1.symm))
      (fun π ↦ (fhTrajValue_stay_le_of_support ρ₀ π fun τ hc ↦ (hconst_bnds τ hc).2.2).trans_eq
        ((hg_val π).trans hv2.symm))
      (hconc π₁ (fun _ ↦ rfl) hcov1) (hconc π₂ (fun _ ↦ by simp [π₂, hs_ne.symm]) hcov2)
      fun π ↦ by rw [hv1, hv2]; linarith only [hsum_ub ρ₀ π]
    rw [show (1 / 2 : ℝ) * min (C - 1) 1 = (C - 1) / 2 by
      rw [min_eq_left (by linarith only [hC2])]; ring]
    exact ⟨μ₀, hne, hfor, hmin⟩

/-- Specialization of `thm_lower` to canonical `Fin S_n` and `Fin A_n` spaces. -/
theorem thm_lower_fin (S_n A_n : ℕ) (hS : 2 ≤ S_n) (hA : 2 ≤ A_n) {C : ℝ} (hC : 1 < C)
    {H N : ℕ} (hH : 2 ≤ H) :
    ∃ μ₁ : PMF (Traj (Fin S_n) (Fin A_n) H),
      ({x : (FhTransition (Fin S_n) (Fin A_n) × (Traj (Fin S_n) (Fin A_n) H → ℝ)) ×
          PMF (Traj (Fin S_n) (Fin A_n) H) |
        InThetaStBar C H x.1.1 x.1.2 x.2}).Nonempty ∧
      (∀ hpi : TrajDataset (Fin S_n) (Fin A_n) H N → FhHistoryPolicy (Fin S_n) (Fin A_n),
        ∃ (PStar : FhTransition (Fin S_n) (Fin A_n)) (rStep : ℕ → Fin S_n → Fin A_n → ℝ)
          (μ₀ : PMF (Traj (Fin S_n) (Fin A_n) H))
          (πStar : FhHistoryPolicy (Fin S_n) (Fin A_n)),
          (∀ h s a, 0 ≤ rStep h s a) ∧
          InThetaStBar C H PStar (fhAdditiveReward H rStep) μ₀ ∧
          IsOptPolicy H PStar (fhAdditiveReward H rStep) πStar ∧
          stepConc H PStar πStar μ₀ ≤ ENNReal.ofReal C ∧
          (1 / 2 : ℝ) * min (C - 1) 1 ≤
            ∫ D, (fhTrajValue H (fhAdditiveReward H rStep) PStar πStar -
                fhTrajValue H (fhAdditiveReward H rStep) PStar (hpi D))
              ∂(trajDatasetMeasure μ₀ μ₁ Real.sigmoid
                (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩)
                (fhAdditiveReward H rStep) N)) ∧
      (1 / 2 : ℝ) * min (C - 1) 1 ≤
        ⨅ hpi : TrajDataset (Fin S_n) (Fin A_n) H N → FhHistoryPolicy (Fin S_n) (Fin A_n),
          ⨆ inst : {x : ((FhTransition (Fin S_n) (Fin A_n) ×
              (Traj (Fin S_n) (Fin A_n) H → ℝ)) × PMF (Traj (Fin S_n) (Fin A_n) H)) ×
              FhHistoryPolicy (Fin S_n) (Fin A_n) //
            InThetaStBar C H x.1.1.1 x.1.1.2 x.1.2 ∧ IsOptPolicy H x.1.1.1 x.1.1.2 x.2},
            ∫ D, (fhTrajValue H inst.1.1.1.2 inst.1.1.1.1 inst.1.2 -
                fhTrajValue H inst.1.1.1.2 inst.1.1.1.1 (hpi D))
              ∂(trajDatasetMeasure inst.1.1.2 μ₁ Real.sigmoid
                (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩)
                inst.1.1.1.2 N) :=
  thm_lower (S := Fin S_n) (A := Fin A_n) (by simpa) (by simpa) hC hH

end PerStepAdditiveLowerBound

/-! ### 6. Repaired Per-Trajectory Lower Bound (`thm:lower2`, `arXiv:2305.14816v2`) -/

section RepairedLowerBounds

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 :=
  match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma enreal_div_ofReal_le_C {p q C : ℝ} (hq : 0 ≤ q) (hEq : q * C = p) {a : ℝ≥0∞}
    (ha : a ≤ ENNReal.ofReal p) : a / ENNReal.ofReal q ≤ ENNReal.ofReal C :=
  ENNReal.div_le_of_le_mul' (ha.trans_eq (by rw [← ENNReal.ofReal_mul hq, hEq]))

private lemma one_le_twoPointPMF_mul_C {α : Type*} {x y : α} (hxy : x ≠ y) {C : ℝ}
    (hC2 : 2 ≤ C) (hp : 1 / C ∈ Set.Icc (0 : ℝ) 1) (z : α) (hz : z = x ∨ z = y) :
    1 ≤ twoPointPMF x y (1 / C) hp z * ENNReal.ofReal C := by
  have hC0 : 0 < C := by linarith
  have hlb : ENNReal.ofReal (1 / C) ≤ twoPointPMF x y (1 / C) hp z := by
    rcases hz with rfl | rfl
    · rw [twoPointPMF_apply_eq_left hxy hp]
    · rw [twoPointPMF_apply_eq_right hxy hp]; exact ENNReal.ofReal_le_ofReal (by
        have : 1 / C ≤ 1 / 2 := (div_le_div_iff₀ hC0 (by norm_num)).mpr (by linarith); linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hlb zero_le)
  rw [← ENNReal.ofReal_mul hp.1, one_div_mul_cancel hC0.ne', ENNReal.ofReal_one]

private lemma fhTrajValue_twoPoint {S : Type u} {A : Type v} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (H : ℕ) (PStar : FhTransition S A)
    (π : FhHistoryPolicy S A) (τStar : Traj S A H) (v : ℝ) :
    fhTrajValue H (fun τ ↦ if τ = τStar then 1 / 2 + v else 1 / 2) PStar π =
      1 / 2 + (fhTrajPMF H PStar π τStar).toReal * v := by
  have hsplit : (fun τ : Traj S A H ↦ if τ = τStar then 1 / 2 + v else 1 / 2) =
      fun τ ↦ (1 / 2 : ℝ) + if τ = τStar then v else 0 := funext fun τ ↦ by split_ifs <;> ring
  rw [hsplit, fhTrajValue_def]; simp_rw [mul_add, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (by rw [← fhTrajValue_def, fhTrajValue_const]) (by simp [mul_ite])

private lemma min_rate_le_eighth_mul_min {C w A R : ℝ} (hw : 0 ≤ w) (hw1 : min 1 (C - 1) = w)
    (hRA : R ≤ 4 * w ^ 2 * A) :
    (1 / 16 : ℝ) * min 1 (min (C - 1) (Real.sqrt R)) ≤ w * min (1 / 2) (Real.sqrt A) / 8 := by
  have hsqrt : Real.sqrt R ≤ 2 * w * Real.sqrt A := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * w), ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hle : (1 / 16 : ℝ) * min 1 (min (C - 1) (Real.sqrt R)) ≤
      (1 / 16 : ℝ) * min w (2 * w * Real.sqrt A) := by
    rw [← min_assoc, hw1]; exact mul_le_mul_of_nonneg_left (min_le_min_left w hsqrt) (by norm_num)
  refine hle.trans_eq ?_
  rw [show (1 / 16 : ℝ) = (1 / 8) * (1 / 2) by norm_num, mul_assoc,
    mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_min_of_nonneg _ _ hw]; ring_nf

private lemma stay_twoPoint_case_concl {S_n A_n k N : ℕ} (hN : 1 ≤ N) {C p_ub R : ℝ}
    (ρ₀ : PMF (Fin S_n)) (μ₀ : PMF (Traj (Fin S_n) (Fin A_n) (k + 1))) (s0 : Fin S_n)
    {a0 a1 : Fin A_n} (ha : a0 ≠ a1) (hp_ub : 0 < p_ub)
    (hμ_le : (μ₀ (fun _ ↦ (s0, a0))).toReal ≤ p_ub) (hw1 : min 1 (C - 1) = (ρ₀ s0).toReal)
    (hRA : R ≤ 2 * (ρ₀ s0).toReal ^ 2 / ((N : ℝ) * p_ub))
    (conc : FhTransition (Fin S_n) (Fin A_n) → FhHistoryPolicy (Fin S_n) (Fin A_n) →
      PMF (Traj (Fin S_n) (Fin A_n) (k + 1)) → ℝ≥0∞)
    (ΘPred : FhTransition (Fin S_n) (Fin A_n) → (Traj (Fin S_n) (Fin A_n) (k + 1) → ℝ) →
      PMF (Traj (Fin S_n) (Fin A_n) (k + 1)) → Prop)
    (hΘ_mk : ∀ r π, (∀ τ, r τ ∈ Set.Icc (0 : ℝ) 1) → IsOptPolicy (k + 1) (stayTransition ρ₀) r π →
      conc (stayTransition ρ₀) π μ₀ ≤ ENNReal.ofReal C → ΘPred (stayTransition ρ₀) r μ₀)
    (hr : ∀ P r μ, ΘPred P r μ → ∀ τ, r τ ∈ Set.Icc (0 : ℝ) 1)
    (hc1 : conc (stayTransition ρ₀) (FhDetMarkovPolicy.toHistoryPolicy (fun _ _ ↦ a0)) μ₀ ≤
      ENNReal.ofReal C)
    (hc2 : conc (stayTransition ρ₀) (FhDetMarkovPolicy.toHistoryPolicy
      (fun _ s ↦ if s = s0 then a1 else a0)) μ₀ ≤ ENNReal.ofReal C) :
    ({x : (FhTransition (Fin S_n) (Fin A_n) × (Traj (Fin S_n) (Fin A_n) (k + 1) → ℝ)) ×
        PMF (Traj (Fin S_n) (Fin A_n) (k + 1)) | ΘPred x.1.1 x.1.2 x.2}).Nonempty ∧
    (∀ hpi : TrajDataset (Fin S_n) (Fin A_n) (k + 1) N → FhHistoryPolicy (Fin S_n) (Fin A_n),
      ∃ PStar rStar μ₀' πStar, ΘPred PStar rStar μ₀' ∧ IsOptPolicy (k + 1) PStar rStar πStar ∧
        conc PStar πStar μ₀' ≤ ENNReal.ofReal C ∧
        (1 / 16 : ℝ) * min 1 (min (C - 1) (Real.sqrt R)) ≤
          suboptInt (k + 1) N PStar rStar μ₀' μ₀ πStar hpi) ∧
    (1 / 16 : ℝ) * min 1 (min (C - 1) (Real.sqrt R)) ≤
      ⨅ hpi : TrajDataset (Fin S_n) (Fin A_n) (k + 1) N → FhHistoryPolicy (Fin S_n) (Fin A_n),
        ⨆ inst : {x : ((FhTransition (Fin S_n) (Fin A_n) ×
            (Traj (Fin S_n) (Fin A_n) (k + 1) → ℝ)) × PMF (Traj (Fin S_n) (Fin A_n) (k + 1))) ×
            FhHistoryPolicy (Fin S_n) (Fin A_n) //
          ΘPred x.1.1.1 x.1.1.2 x.1.2 ∧ IsOptPolicy (k + 1) x.1.1.1 x.1.1.2 x.2},
          suboptInt (k + 1) N inst.1.1.1.1 inst.1.1.1.2 inst.1.1.2 μ₀ inst.1.2 hpi := by
  have : Nonempty (TrajDataset (Fin S_n) (Fin A_n) (k + 1) N →
      FhHistoryPolicy (Fin S_n) (Fin A_n)) := ⟨fun _ _ _ ↦ PMF.pure a0⟩
  let x := min (1 / 2 : ℝ) (Real.sqrt (1 / (2 * (N : ℝ) * p_ub)))
  let PStar : FhTransition (Fin S_n) (Fin A_n) := stayTransition ρ₀
  let τStar : Traj (Fin S_n) (Fin A_n) (k + 1) := fun _ ↦ (s0, a0)
  let r₁ : Traj (Fin S_n) (Fin A_n) (k + 1) → ℝ := fun τ ↦ if τ = τStar then 1 / 2 + x else 1 / 2
  let r₂ : Traj (Fin S_n) (Fin A_n) (k + 1) → ℝ := fun τ ↦ if τ = τStar then 1 / 2 - x else 1 / 2
  let π₁ : FhDetMarkovPolicy (Fin S_n) (Fin A_n) := fun _ _ ↦ a0
  let π₂ : FhDetMarkovPolicy (Fin S_n) (Fin A_n) := fun _ s ↦ if s = s0 then a1 else a0
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hx12 : x ≤ 1 / 2 := min_le_left _ _
  have hx0 : 0 ≤ x := le_min (by norm_num) (Real.sqrt_nonneg _)
  have hN_kl : (N : ℝ) * p_ub * x ^ 2 ≤ 1 / 2 := (mul_le_mul_of_nonneg_left
    (((sq_le_sq₀ hx0 (Real.sqrt_nonneg _)).mpr (min_le_right _ _)).trans_eq
      (Real.sq_sqrt (by positivity))) (by positivity)).trans_eq (by field_simp [hp_ub.ne', hN0.ne'])
  have hr1 (τ) : r₁ τ ∈ Set.Icc (0 : ℝ) 1 := by dsimp [r₁]; split_ifs <;> constructor <;> linarith
  have hr2 (τ) : r₂ τ ∈ Set.Icc (0 : ℝ) 1 := by dsimp [r₂]; split_ifs <;> constructor <;> linarith
  have hpmf1 : fhTrajPMF (k + 1) PStar π₁.toHistoryPolicy τStar = ρ₀ s0 := by
    dsimp only [PStar, τStar, π₁]; rw [fhTrajPMF_stay_det]; simp
  have hpmf2 : fhTrajPMF (k + 1) PStar π₂.toHistoryPolicy τStar = 0 := by
    dsimp only [PStar, τStar, π₂]; rw [fhTrajPMF_stay_det]; simp [ha]
  have hr2_eq : r₂ = fun τ ↦ if τ = τStar then 1 / 2 + (-x) else 1 / 2 :=
    funext fun τ ↦ by dsimp only [r₂]; split_ifs <;> ring
  have ho1 : IsOptPolicy (k + 1) PStar r₁ π₁.toHistoryPolicy := fun π ↦ by
    rw [fhTrajValue_twoPoint, fhTrajValue_twoPoint, hpmf1]
    linarith [mul_le_mul_of_nonneg_right
      (fhTrajPMF_toReal_le_init_stay (Nat.succ_pos k) ρ₀ π τStar) hx0]
  have ho2 : IsOptPolicy (k + 1) PStar r₂ π₂.toHistoryPolicy := fun π ↦ by
    rw [hr2_eq, fhTrajValue_twoPoint, fhTrajValue_twoPoint, hpmf2, ENNReal.toReal_zero, zero_mul]
    linarith [mul_nonneg (ENNReal.toReal_nonneg (a := fhTrajPMF (k + 1) PStar π τStar)) hx0]
  let P₁m := trajDatasetMeasure μ₀ μ₀ Real.sigmoid sigmoid_mem_Icc r₁ N
  let P₂m := trajDatasetMeasure μ₀ μ₀ Real.sigmoid sigmoid_mem_Icc r₂ N
  have hkl1 : klDiv (trajSamplePMF μ₀ μ₀ Real.sigmoid sigmoid_mem_Icc r₂).toMeasure
      (trajSamplePMF μ₀ μ₀ Real.sigmoid sigmoid_mem_Icc r₁).toMeasure ≤
      ENNReal.ofReal (p_ub * x ^ 2) := by
    rw [hr2_eq, show r₁ = fun τ ↦ if τ = τStar then 1 / 2 - (-x) else 1 / 2 from
      funext fun τ ↦ by dsimp only [r₁]; split_ifs <;> ring]
    refine (klDiv_trajSamplePMF_twoPoint_le μ₀ τStar (-x)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [neg_sq]; exact mul_le_mul_of_nonneg_right
      (by nlinarith [ENNReal.toReal_nonneg (a := μ₀ τStar)]) (sq_nonneg x)
  have hklN : klDiv P₂m P₁m ≤ ENNReal.ofReal ((N : ℝ) * p_ub * x ^ 2) := by
    dsimp only [P₁m, P₂m]; rw [trajDatasetMeasure_def, trajDatasetMeasure_def,
      ← ENNReal.ofReal_toReal (klDiv_pi_const_ne_top (ne_top_of_le_ne_top
        ENNReal.ofReal_ne_top hkl1)), toReal_klDiv_pi_fin_const, mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    simpa [ENNReal.toReal_ofReal (mul_nonneg hp_ub.le (sq_nonneg x))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl1
  have hrate : (1 / 16 : ℝ) * min 1 (min (C - 1) (Real.sqrt R)) ≤ (ρ₀ s0).toReal * x / 8 :=
    min_rate_le_eighth_mul_min ENNReal.toReal_nonneg hw1 (hRA.trans_eq (by ring))
  have hsqrt_le : Real.sqrt (((N : ℝ) * p_ub * x ^ 2) / 2) ≤ 1 / 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hfor : ∀ hpi : TrajDataset (Fin S_n) (Fin A_n) (k + 1) N →
      FhHistoryPolicy (Fin S_n) (Fin A_n), ∃ PStar' rStar μ₀' πStar,
      ΘPred PStar' rStar μ₀' ∧ IsOptPolicy (k + 1) PStar' rStar πStar ∧
      conc PStar' πStar μ₀' ≤ ENNReal.ofReal C ∧
      (1 / 16 : ℝ) * min 1 (min (C - 1) (Real.sqrt R)) ≤
        suboptInt (k + 1) N PStar' rStar μ₀' μ₀ πStar hpi := fun hpi ↦ by
    let L₁ (D : TrajDataset (Fin S_n) (Fin A_n) (k + 1) N) : ℝ :=
      fhTrajValue (k + 1) r₁ PStar π₁.toHistoryPolicy - fhTrajValue (k + 1) r₁ PStar (hpi D)
    let L₂ (D : TrajDataset (Fin S_n) (Fin A_n) (k + 1) N) : ℝ :=
      fhTrajValue (k + 1) r₂ PStar π₂.toHistoryPolicy - fhTrajValue (k + 1) r₂ PStar (hpi D)
    have hsum (D) : (ρ₀ s0).toReal * x ≤ L₁ D + L₂ D := by
      dsimp only [L₁, L₂, r₁]; rw [hr2_eq]; simp_rw [fhTrajValue_twoPoint]
      rw [hpmf1, hpmf2, ENNReal.toReal_zero, zero_mul]; linarith
    have hlb := two_point_integral_lower_bound P₁m P₂m L₁ L₂
      (mul_nonneg ENNReal.toReal_nonneg hx0) (mul_nonneg (mul_nonneg (Nat.cast_nonneg N)
        hp_ub.le) (sq_nonneg x)) hklN hsum (fun D ↦ sub_nonneg.mpr (ho1 (hpi D)))
      (fun D ↦ sub_nonneg.mpr (ho2 (hpi D))) Integrable.of_finite Integrable.of_finite
    have hmid : (ρ₀ s0).toReal * x / 8 ≤
        ((ρ₀ s0).toReal * x / 4) * (1 - Real.sqrt (((N : ℝ) * p_ub * x ^ 2) / 2)) := by
      nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := ρ₀ s0)) hx0, hsqrt_le]
    rcases le_max_iff.mp (hmid.trans hlb) with h1 | h2
    · exact ⟨PStar, r₁, μ₀, π₁.toHistoryPolicy, hΘ_mk _ _ hr1 ho1 hc1, ho1, hc1, hrate.trans h1⟩
    · exact ⟨PStar, r₂, μ₀, π₂.toHistoryPolicy, hΘ_mk _ _ hr2 ho2 hc2, ho2, hc2, hrate.trans h2⟩
  obtain ⟨P0, r0, μ00, _, hθ0, _⟩ := hfor (fun _ _ _ ↦ PMF.pure a0)
  refine ⟨⟨((P0, r0), μ00), hθ0⟩, hfor, le_ciInf fun hpi ↦ ?_⟩
  obtain ⟨P, r, μ, π, hθ, ho, _, hl⟩ := hfor hpi
  refine hl.trans (le_ciSup (f := fun inst : {x : ((FhTransition (Fin S_n) (Fin A_n) ×
      (Traj (Fin S_n) (Fin A_n) (k + 1) → ℝ)) × PMF (Traj (Fin S_n) (Fin A_n) (k + 1))) ×
      FhHistoryPolicy (Fin S_n) (Fin A_n) //
      ΘPred x.1.1.1 x.1.1.2 x.1.2 ∧ IsOptPolicy (k + 1) x.1.1.1 x.1.1.2 x.2} ↦
      suboptInt (k + 1) N inst.1.1.1.1 inst.1.1.1.2 inst.1.1.2 μ₀ inst.1.2 hpi)
    ⟨1, by rintro _ ⟨i, rfl⟩; exact (trajSubopt_integral_mem_Icc (hr _ _ _ i.2.1) i.2.2 hpi).2⟩
    ⟨(((P, r), μ), π), hθ, ho⟩)

/-- **Repaired Theorem 3 (`thm:lower2`)** (`known.tex:208-215`, `proof_lower.tex:492-590`,
`arXiv:2305.14816v2`, noting `proof_lower.tex:588` prints `\Theta_{\mathrm{st}}(C)` for
`\Theta_{\mathrm{tr}}(C)`): for all `C > 1`, `H ≥ 1`, and `N ≥ 1`, there exist finite spaces
`Fin S_n`, `Fin A_n` (`1 ≤ S_n, 2 ≤ A_n`) and a distribution `μ₁` on `Traj` such that `Θ_tr(C)`
is nonempty and the minimax suboptimality is bounded below by
`(1 / 16) * min 1 (min (C - 1) √((C - 1) / N))`. -/
theorem thm_lower2_repaired {C : ℝ} (hC : 1 < C) {H N : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N) :
    ∃ (S_n A_n : ℕ) (μ₁ : PMF (Traj (Fin S_n) (Fin A_n) H)), 1 ≤ S_n ∧ 2 ≤ A_n ∧
      ({x : (FhTransition (Fin S_n) (Fin A_n) × (Traj (Fin S_n) (Fin A_n) H → ℝ)) ×
          PMF (Traj (Fin S_n) (Fin A_n) H) | InThetaTr C H x.1.1 x.1.2 x.2}).Nonempty ∧
      (∀ hpi : TrajDataset (Fin S_n) (Fin A_n) H N → FhHistoryPolicy (Fin S_n) (Fin A_n),
        ∃ (PStar : FhTransition (Fin S_n) (Fin A_n)) (rStar : Traj (Fin S_n) (Fin A_n) H → ℝ)
          (μ₀ : PMF (Traj (Fin S_n) (Fin A_n) H)) (πStar : FhHistoryPolicy (Fin S_n) (Fin A_n)),
          InThetaTr C H PStar rStar μ₀ ∧ IsOptPolicy H PStar rStar πStar ∧
          trajConc H PStar πStar μ₀ ≤ ENNReal.ofReal C ∧
          (1 / 16 : ℝ) * min 1 (min (C - 1) (Real.sqrt ((C - 1) / (N : ℝ)))) ≤
            ∫ D, (fhTrajValue H rStar PStar πStar - fhTrajValue H rStar PStar (hpi D))
              ∂(trajDatasetMeasure μ₀ μ₁ Real.sigmoid
                (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩) rStar N)) ∧
      (1 / 16 : ℝ) * min 1 (min (C - 1) (Real.sqrt ((C - 1) / (N : ℝ)))) ≤
        ⨅ hpi : TrajDataset (Fin S_n) (Fin A_n) H N → FhHistoryPolicy (Fin S_n) (Fin A_n),
          ⨆ inst : {x : ((FhTransition (Fin S_n) (Fin A_n) ×
              (Traj (Fin S_n) (Fin A_n) H → ℝ)) × PMF (Traj (Fin S_n) (Fin A_n) H)) ×
              FhHistoryPolicy (Fin S_n) (Fin A_n) //
            InThetaTr C H x.1.1.1 x.1.1.2 x.1.2 ∧ IsOptPolicy H x.1.1.1 x.1.1.2 x.2},
            ∫ D, (fhTrajValue H inst.1.1.1.2 inst.1.1.1.1 inst.1.2 -
                fhTrajValue H inst.1.1.1.2 inst.1.1.1.1 (hpi D))
              ∂(trajDatasetMeasure inst.1.1.2 μ₁ Real.sigmoid
                (fun x ↦ Set.mem_Icc.mpr ⟨Real.sigmoid_nonneg x, Real.sigmoid_le_one x⟩)
                inst.1.1.1.2 N) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hH
  have hC0 : 0 < C := lt_trans zero_lt_one hC; have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs_ne : (0 : Fin 2) ≠ 1 := (by decide); by_cases hC2 : C < 2
  · have hρ₀ : C - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hρb : 2 * (C - 1) / C ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hC0).mpr (by linarith)⟩
    let ρ₀ : PMF (Fin 2) := twoPointPMF 0 1 (C - 1) hρ₀
    let τStar : Traj (Fin 2) (Fin 2) (k + 1) := fun _ ↦ (0, 0)
    let τDagger : Traj (Fin 2) (Fin 2) (k + 1) := fun _ ↦ (0, 1)
    let τTwo : Traj (Fin 2) (Fin 2) (k + 1) := fun _ ↦ (1, 0)
    have hsd : τStar ≠ τDagger := fun h ↦ hs_ne (congrArg (fun f ↦ (f 0).2) h)
    have hst : τStar ≠ τTwo := fun h ↦ hs_ne (congrArg (fun f ↦ (f 0).1) h)
    have hdt : τDagger ≠ τTwo := fun h ↦ hs_ne (congrArg (fun f ↦ (f 0).1) h)
    let μ₀ : PMF (Traj (Fin 2) (Fin 2) (k + 1)) :=
      threePointPMF τStar τDagger τTwo (2 * (C - 1) / C) hρb
    have hμ_star : μ₀ τStar = ENNReal.ofReal ((C - 1) / C) :=
      (threePointPMF_left hsd hst hρb).trans (by congr 1; ring)
    have hμ_dag : μ₀ τDagger = ENNReal.ofReal ((C - 1) / C) :=
      (threePointPMF_mid hsd hdt hρb).trans (by congr 1; ring)
    have hμ_two : μ₀ τTwo = ENNReal.ofReal ((2 - C) / C) :=
      (threePointPMF_right hst hdt hρb).trans (by congr 1; field_simp [hC0.ne']; ring)
    have hρ0_val : (ρ₀ 0).toReal = C - 1 := by
      rw [twoPointPMF_apply_eq_left hs_ne hρ₀, ENNReal.toReal_ofReal (by linarith)]
    have hμ_le : (μ₀ τStar).toReal ≤ C - 1 := by
      rw [hμ_star, ENNReal.toReal_ofReal (by positivity)]; exact div_le_self (by linarith) hC.le
    have hRA : (C - 1) / (N : ℝ) ≤ 2 * (ρ₀ 0).toReal ^ 2 / ((N : ℝ) * (C - 1)) := by
      rw [hρ0_val, div_le_div_iff₀ hN0 (by positivity)]; nlinarith [sq_nonneg (C - 1), hN0.le]
    have hconc (a0 : Fin 2) (π : FhDetMarkovPolicy (Fin 2) (Fin 2)) (hπ0 : ∀ t, π t 0 = a0)
        (hπ1 : ∀ t, π t 1 = 0) :
        trajConc (k + 1) (stayTransition ρ₀) π.toHistoryPolicy μ₀ ≤ ENNReal.ofReal C := by
      rw [trajConc_def]; refine iSup_le fun τ ↦ ?_; rw [fhTrajPMF_stay_det]
      rcases fin2_eq_zero_or_one (τ 0).1 with h0 | h0
      · simp only [h0, hπ0 _]; split_ifs with hall
        · have hμt : μ₀ τ = ENNReal.ofReal ((C - 1) / C) := by
            rcases fin2_eq_zero_or_one a0 with rfl | rfl <;>
              [rw [funext hall, hμ_star]; rw [funext hall, hμ_dag]]
          dsimp only [stayTransition, ρ₀]; rw [twoPointPMF_apply_eq_left hs_ne hρ₀, hμt]
          exact enreal_div_ofReal_le_C (by positivity) (by field_simp [hC0.ne']) le_rfl
        · rw [ENNReal.zero_div]; exact zero_le
      · simp only [h0, hπ1 _]; split_ifs with hall
        · have hτ : τ = τTwo := funext hall; subst hτ; dsimp only [stayTransition, ρ₀]
          rw [twoPointPMF_apply_eq_right hs_ne hρ₀, hμ_two]
          exact enreal_div_ofReal_le_C (by positivity) (by field_simp [hC0.ne']; ring) le_rfl
        · rw [ENNReal.zero_div]; exact zero_le
    obtain ⟨hne, hfor, hmin⟩ := stay_twoPoint_case_concl hN ρ₀ μ₀ 0 hs_ne (by linarith)
      hμ_le (by rw [hρ0_val]; exact min_eq_right (by linarith)) hRA
      (trajConc (k + 1)) (InThetaTr C (k + 1)) (fun r π hr ho hc ↦ ⟨hr, π, ho, hc⟩)
      (fun _ _ _ h ↦ h.1) (hconc 0 _ (fun _ ↦ rfl) (fun _ ↦ rfl))
      (hconc 1 _ (fun _ ↦ rfl) (fun _ ↦ by simp [hs_ne.symm]))
    exact ⟨2, 2, μ₀, by omega, le_rfl, hne, hfor, hmin⟩
  · have hC2 : 2 ≤ C := le_of_not_gt hC2; let ρ₀ : PMF (Fin 1) := PMF.pure 0
    have hp : 1 / C ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hC0).mpr (by linarith)⟩
    let τStar : Traj (Fin 1) (Fin 2) (k + 1) := fun _ ↦ (0, 0)
    let τDagger : Traj (Fin 1) (Fin 2) (k + 1) := fun _ ↦ (0, 1)
    have hsd : τStar ≠ τDagger := fun h ↦ hs_ne (congrArg (fun f ↦ (f 0).2) h)
    let μ₀ : PMF (Traj (Fin 1) (Fin 2) (k + 1)) := twoPointPMF τStar τDagger (1 / C) hp
    have hρ0_val : (ρ₀ 0).toReal = 1 := by simp [ρ₀]
    have hμ_le : (μ₀ τStar).toReal ≤ 1 / C := by
      rw [twoPointPMF_apply_eq_left hsd hp, ENNReal.toReal_ofReal hp.1]
    have hRA : (C - 1) / (N : ℝ) ≤ 2 * (ρ₀ 0).toReal ^ 2 / ((N : ℝ) * (1 / C)) := by
      rw [hρ0_val, div_le_div_iff₀ hN0 (by positivity)]; field_simp; nlinarith [hN0.le]
    have hconc (a0 : Fin 2) (π : FhDetMarkovPolicy (Fin 1) (Fin 2)) (hπ0 : ∀ t, π t 0 = a0) :
        trajConc (k + 1) (stayTransition ρ₀) π.toHistoryPolicy μ₀ ≤ ENNReal.ofReal C := by
      rw [trajConc_def]; refine iSup_le fun τ ↦ ?_; rw [fhTrajPMF_stay_det]
      have h0 : (τ 0).1 = 0 := Subsingleton.elim _ _; simp only [h0, hπ0 _]; split_ifs with hall
      · refine ENNReal.div_le_of_le_mul' ((PMF.coe_le_one _ _).trans
          (one_le_twoPointPMF_mul_C hsd hC2 hp τ ?_))
        rcases fin2_eq_zero_or_one a0 with rfl | rfl <;>
          [exact Or.inl (funext hall); exact Or.inr (funext hall)]
      · rw [ENNReal.zero_div]; exact zero_le
    obtain ⟨hne, hfor, hmin⟩ := stay_twoPoint_case_concl hN ρ₀ μ₀ 0 hs_ne (by positivity)
      hμ_le (by rw [hρ0_val]; exact min_eq_left (by linarith)) hRA
      (trajConc (k + 1)) (InThetaTr C (k + 1)) (fun r π hr ho hc ↦ ⟨hr, π, ho, hc⟩)
      (fun _ _ _ h ↦ h.1) (hconc 0 _ (fun _ ↦ rfl)) (hconc 1 _ (fun _ ↦ rfl))
    exact ⟨1, 2, μ₀, le_rfl, le_rfl, hne, hfor, hmin⟩

end RepairedLowerBounds

end Papers.arxiv_2305_14816

end
end
