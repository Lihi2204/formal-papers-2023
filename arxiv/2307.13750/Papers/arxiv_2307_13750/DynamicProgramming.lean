module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salar Fattahi, Andres Gomez, "Solution Path
   of Time-varying Markov Random Fields with Discrete Regularization", arXiv:2307.13750,
   https://arxiv.org/abs/2307.13750. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13750.Defs

/-!
# Dynamic Programming for Fixed Parameter and Entire Solution Path

Formalizes Sections 5, 5.1, and 5.2 of Salar Fattahi and Andrés Gómez, *"Solution Path of
Time-varying Markov Random Fields with Discrete Regularization"* (`arXiv:2307.13750v1`).

## Main declarations

- `gammaOneCoordSolver`, `isCoordProxGLOptimal_gammaOneCoordSolver`, `scaled1DObjective`,
  `IsIntervalFeasible`, `IsScaled1DOptimal`, `isCoordProxGLOptimal_iff_isScaled1DOptimal`.
- `dpValueV`, `subproblemValueF`, `isGLB_dpValueV_zero_succ`, `dpValueV_eq_min_recursion`,
  `computeFixedDP`, `fixedDPComparisons`, `computeFixedDP_eq_dpValueV`, `fixedDPComparisons_le`.
- `paramValueNu`, `isScaled1DOptimal_card_optimal`, `paramValueNu_eq_iInf_recursion`,
  `ofReal_dpValueV_zero_succ_eq_iInf_paramValueNu`, `computeParametricDP`, `evalParametricPath`,
  `parametricDPComparisons`, `computeParametricDP_eq_paramValueNu`,
  `evalParametricPath_eq_ofReal_dpValueV`, `parametricDPComparisons_le`.

## Source correspondence

- Closed-form $\gamma = 1$ & Eq. `eq:opt` (`main_arXiv.tex:491-498`) -> Section 5.
- Eqs. `eq_v`, `eq:defCont`, `eq:recursion`, Lemmas 1–2 (`main_arXiv.tex:507-541`) -> Section 5.1.
- Eqs. `eq:optCard`, `eq:recursionParam`, Lemmas 3–4 (`main_arXiv.tex:546-582`) -> Section 5.2.
-/

@[expose] public section

namespace Papers.arxiv_2307_13750

open Set
open scoped BigOperators

/-! ### Section 5: Closed-form $\gamma = 1$ solver and scaled 1D interval problem -/

private lemma temporalPenalty_zero_le_one (x : ℝ) : temporalPenalty 0 x ≤ 1 := by
  by_cases hx : x = 0 <;> [simp [hx]; rw [temporalPenalty_zero_left_of_ne_zero hx]]

/-- Pointwise interval feasibility $\ell_t \le \theta_t \le u_t$ for all $t \in \{0, \dots, T\}$. -/
def IsIntervalFeasible {T : ℕ} (ℓ u θ : Fin (T + 1) → ℝ) : Prop := ∀ t, ℓ t ≤ θ t ∧ θ t ≤ u t
@[simp] lemma isIntervalFeasible_iff {T : ℕ} {ℓ u θ : Fin (T + 1) → ℝ} :
    IsIntervalFeasible ℓ u θ ↔ ∀ t, ℓ t ≤ θ t ∧ θ t ≤ u t := Iff.rfl

/-- Box feasibility $|\theta_t - c_t| \le \lambda_t$ is equivalent to interval feasibility. -/
theorem isCoordProxGLFeasible_iff_isIntervalFeasible {T : ℕ} {c lam θ : Fin (T + 1) → ℝ} :
    IsCoordProxGLFeasible c lam θ ↔ IsIntervalFeasible (c - lam) (c + lam) θ := by
  rw [isCoordProxGLFeasible_iff, isIntervalFeasible_iff]; refine forall_congr' fun t ↦ ?_
  rw [abs_le, Pi.sub_apply, Pi.add_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Closed-form coordinatewise `(ProxGL)` solution at $\gamma = 1$. -/
noncomputable def gammaOneCoordSolver {T : ℕ} (c lam : Fin (T + 1) → ℝ) (t : Fin (T + 1)) : ℝ :=
  Set.indicator {s : Fin (T + 1) | 0 ∉ Set.Icc (c s - lam s) (c s + lam s)} c t

/-- At $\gamma = 1$, `gammaOneCoordSolver c lam` achieves `IsCoordProxGLOptimal 1 q c lam`. -/
theorem isCoordProxGLOptimal_gammaOneCoordSolver {T : ℕ} (q : ℝ)
    {c lam : Fin (T + 1) → ℝ} (hlam : ∀ t : Fin (T + 1), 0 ≤ lam t) :
    IsCoordProxGLOptimal 1 q c lam (gammaOneCoordSolver c lam) := by
  let S : Set (Fin (T + 1)) := {s | 0 ∉ Set.Icc (c s - lam s) (c s + lam s)}
  rw [isCoordProxGLOptimal_iff, isCoordProxGLFeasible_iff_isIntervalFeasible]
  refine ⟨fun t ↦ ?_, fun θ hθ ↦ ?_⟩
  · by_cases h0 : 0 ∈ Set.Icc (c t - lam t) (c t + lam t)
    · simpa [show gammaOneCoordSolver c lam t = 0 from
        Set.indicator_of_notMem (show t ∉ S from not_not.mpr h0) c] using Set.mem_Icc.mp h0
    · rw [Pi.sub_apply, Pi.add_apply,
        show gammaOneCoordSolver c lam t = c t from Set.indicator_of_mem h0 c]
      exact ⟨by linarith [hlam t], by linarith [hlam t]⟩
  · rw [isCoordProxGLFeasible_iff_isIntervalFeasible] at hθ
    rw [coordProxGLObjective_def, coordProxGLObjective_def]
    simp only [one_mul, sub_self, zero_mul, add_zero]; refine Finset.sum_le_sum fun t _ ↦ ?_
    by_cases h0 : 0 ∈ Set.Icc (c t - lam t) (c t + lam t)
    · rw [show gammaOneCoordSolver c lam t = 0 from
        Set.indicator_of_notMem (show t ∉ S from not_not.mpr h0) c, temporalPenalty_zero_left_zero]
      exact temporalPenalty_nonneg le_rfl (θ t)
    · have hne : θ t ≠ 0 := fun hz ↦ h0 (Set.mem_Icc.mpr
        ⟨by linarith [(hθ t).1, Pi.sub_apply c lam t],
          by linarith [(hθ t).2, Pi.add_apply c lam t]⟩)
      rw [temporalPenalty_zero_left_of_ne_zero hne]; exact temporalPenalty_zero_le_one _

/-- Scaled 1D objective (`eq:opt`). -/
noncomputable def scaled1DObjective {T : ℕ} (γBar q : ℝ) (θ : Fin (T + 1) → ℝ) : ℝ :=
  γBar * (∑ t : Fin (T + 1), temporalPenalty 0 (θ t)) +
    ∑ s : Fin T, temporalPenalty q (θ s.succ - θ s.castSucc)
lemma scaled1DObjective_def {T : ℕ} (γBar q : ℝ) (θ : Fin (T + 1) → ℝ) :
    scaled1DObjective γBar q θ = γBar * (∑ t : Fin (T + 1), temporalPenalty 0 (θ t)) +
      ∑ s : Fin T, temporalPenalty q (θ s.succ - θ s.castSucc) := rfl
lemma scaled1DObjective_nonneg {T : ℕ} {γBar q : ℝ} (hγ : 0 ≤ γBar) (hq : 0 ≤ q)
    (θ : Fin (T + 1) → ℝ) : 0 ≤ scaled1DObjective γBar q θ :=
  add_nonneg (mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ temporalPenalty_nonneg le_rfl _))
    (Finset.sum_nonneg fun _ _ ↦ temporalPenalty_nonneg hq _)

/-- Global optimality for minimizing `scaled1DObjective γBar q` over `IsIntervalFeasible ℓ u`. -/
def IsScaled1DOptimal {T : ℕ} (γBar q : ℝ) (ℓ u θHat : Fin (T + 1) → ℝ) : Prop :=
  IsIntervalFeasible ℓ u θHat ∧ ∀ θ, IsIntervalFeasible ℓ u θ →
    scaled1DObjective γBar q θHat ≤ scaled1DObjective γBar q θ
@[simp] lemma isScaled1DOptimal_iff {T : ℕ} {γBar q : ℝ} {ℓ u θHat : Fin (T + 1) → ℝ} :
    IsScaled1DOptimal γBar q ℓ u θHat ↔ IsIntervalFeasible ℓ u θHat ∧
      ∀ θ, IsIntervalFeasible ℓ u θ →
        scaled1DObjective γBar q θHat ≤ scaled1DObjective γBar q θ := Iff.rfl

/-- For $\gamma < 1$, coordinatewise `(ProxGL)` optimality is equivalent to `IsScaled1DOptimal`. -/
theorem isCoordProxGLOptimal_iff_isScaled1DOptimal {T : ℕ} {γ q : ℝ} (hγ : γ < 1)
    {c lam θHat : Fin (T + 1) → ℝ} : IsCoordProxGLOptimal γ q c lam θHat ↔
      IsScaled1DOptimal (γ / (1 - γ)) q (c - lam) (c + lam) θHat := by
  have hpos : 0 < 1 - γ := sub_pos.mpr hγ
  have hsc (θ : Fin (T + 1) → ℝ) :
      coordProxGLObjective γ q θ = (1 - γ) * scaled1DObjective (γ / (1 - γ)) q θ := by
    rw [coordProxGLObjective_def, scaled1DObjective_def, mul_add, ← mul_assoc,
      mul_div_cancel₀ _ hpos.ne']
  rw [isCoordProxGLOptimal_iff, isScaled1DOptimal_iff, isCoordProxGLFeasible_iff_isIntervalFeasible]
  refine and_congr_right fun _ ↦ forall_congr' fun θ ↦ ?_
  rw [isCoordProxGLFeasible_iff_isIntervalFeasible, hsc, hsc, mul_le_mul_iff_right₀ hpos]

/-! ### Section 5.1: Subproblem value functions $v(a, b)$ and $f(a, b)$, Bellman recursion -/

private lemma card_filter_subinterval {T a b : ℕ} (hb : b ≤ T + 1) :
    (Finset.univ.filter fun t : Fin (T + 1) ↦ a ≤ (t : ℕ) ∧ (t : ℕ) < b).card = b - a := by
  rw [← Nat.card_Ico a b, ← Finset.card_image_of_injective _ Fin.val_injective]; congr 1; ext m
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
  exact ⟨by rintro ⟨_, h, rfl⟩; exact h, fun h ↦ ⟨⟨m, by omega⟩, h, rfl⟩⟩
private lemma sum_abs_filter_le {T a b : ℕ} (hb : b ≤ T + 1) (θ : Fin (T + 1) → ℝ) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ a ≤ (s : ℕ) ∧ (s : ℕ) < b),
      temporalPenalty 0 (θ s)) ≤ ((b - a : ℕ) : ℝ) :=
  (Finset.sum_le_sum fun s _ ↦ temporalPenalty_zero_le_one (θ s)).trans_eq <| by
    rw [Finset.sum_const, card_filter_subinterval hb, nsmul_eq_mul, mul_one]
private lemma sum_abs_filter_eq {T a b : ℕ} (hb : b ≤ T + 1) {θ : Fin (T + 1) → ℝ}
    (hne : ∀ s : Fin (T + 1), a ≤ (s : ℕ) → (s : ℕ) < b → θ s ≠ 0) :
    (∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ a ≤ (s : ℕ) ∧ (s : ℕ) < b),
      temporalPenalty 0 (θ s)) = ((b - a : ℕ) : ℝ) := by
  rw [Finset.sum_congr rfl fun s hs ↦ temporalPenalty_zero_left_of_ne_zero
    (hne s (Finset.mem_filter.mp hs).2.1 (Finset.mem_filter.mp hs).2.2),
    Finset.sum_const, card_filter_subinterval hb, nsmul_eq_mul, mul_one]

/-- Subinterval box feasibility $\ell_t \le \theta_t \le u_t$ for all $t \in [a, b)$. -/
def IsSubintervalFeasible {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (a b : ℕ) (θ : Fin (T + 1) → ℝ) : Prop :=
  ∀ t : Fin (T + 1), a ≤ (t : ℕ) → (t : ℕ) < b → ℓ t ≤ θ t ∧ θ t ≤ u t
@[simp] lemma isSubintervalFeasible_iff {T : ℕ} {ℓ u : Fin (T + 1) → ℝ} {a b : ℕ}
    {θ : Fin (T + 1) → ℝ} : IsSubintervalFeasible ℓ u a b θ ↔
      ∀ t : Fin (T + 1), a ≤ (t : ℕ) → (t : ℕ) < b → ℓ t ≤ θ t ∧ θ t ≤ u t := Iff.rfl

/-- Pure-temporal subproblem objective on $[a, b)$ (`eq:defCont`). -/
noncomputable def subproblemObjF {T : ℕ} (q : ℝ) (a b : ℕ) (θ : Fin (T + 1) → ℝ) : ℝ :=
  if h : a < b ∧ b ≤ T + 1 then
    (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ a ≤ (s : ℕ) ∧ (s : ℕ) + 1 < b),
        temporalPenalty q (θ s.succ - θ s.castSucc)) +
      (if 0 < a then temporalPenalty q (θ ⟨a, by omega⟩) else 0) +
      (if b < T + 1 then temporalPenalty q (θ ⟨b - 1, by omega⟩) else 0)
  else 0

/-- Fixed-parameter subproblem objective on $[a, b)$ (`eq_v`). -/
noncomputable def dpObjV {T : ℕ} (γBar q : ℝ) (a b : ℕ) (θ : Fin (T + 1) → ℝ) : ℝ :=
  if a < b ∧ b ≤ T + 1 then
    γBar * (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ a ≤ (t : ℕ) ∧ (t : ℕ) < b),
        temporalPenalty 0 (θ t)) + subproblemObjF q a b θ
  else 0

private lemma dpObjV_zero_gamma {T : ℕ} (q : ℝ) (a b : ℕ) (θ : Fin (T + 1) → ℝ) :
    dpObjV 0 q a b θ = subproblemObjF q a b θ := by
  by_cases h : a < b ∧ b ≤ T + 1 <;> simp [dpObjV, subproblemObjF, h]
private def clampSub {T : ℕ} (a b : ℕ) (θ : Fin (T + 1) → ℝ) (t : Fin (T + 1)) : ℝ :=
  if a ≤ (t : ℕ) ∧ (t : ℕ) < b then θ t else 0
private lemma dpObjV_eq_scaled_clamp {T : ℕ} {γBar q : ℝ} (hq : 0 ≤ q) {a b : ℕ}
    (hb : b ≤ T + 1) (θ : Fin (T + 1) → ℝ) :
    dpObjV γBar q a b θ = scaled1DObjective γBar q (clampSub a b θ) := by
  by_cases hab : a < b
  · simp only [dpObjV, subproblemObjF, hab, hb, and_self, ↓reduceIte, ↓reduceDIte,
      scaled1DObjective_def]; congr 1
    · congr 1; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [clampSub]; split_ifs <;> first | rfl | exact temporalPenalty_zero_left_zero.symm
    · have hpt (m : ℕ) (v : ℝ) : (∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) + 1 = m), v) =
          if 0 < m ∧ m ≤ T then v else 0 := by
        split_ifs with hm
        · rw [show Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) + 1 = m) = {⟨m - 1, by omega⟩} by
            ext s; simp [Fin.ext_iff]; omega]; simp
        · exact Finset.sum_eq_zero fun s hs ↦ by
            simp only [Finset.mem_filter] at hs; have := s.isLt; omega
      have ht (s : Fin T) :
          temporalPenalty q (clampSub a b θ s.succ - clampSub a b θ s.castSucc) =
            (if a ≤ (s : ℕ) ∧ (s : ℕ) + 1 < b then temporalPenalty q (θ s.succ - θ s.castSucc)
              else 0) + (if (s : ℕ) + 1 = a then temporalPenalty q (θ ⟨a, by omega⟩) else 0) +
            (if (s : ℕ) + 1 = b then temporalPenalty q (θ ⟨b - 1, by omega⟩) else 0) := by
        simp only [clampSub, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> try omega
        · simp
        · rw [show s.succ = ⟨a, by omega⟩ from Fin.ext (by simp; omega)]; simp
        · rw [show s.castSucc = ⟨b - 1, by omega⟩ from Fin.ext (by simp; omega)]
          simp [temporalPenalty_neg]
        · simp [temporalPenalty_zero_right hq]
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_filter, hpt]
      congr 1; · congr 1; simp [show a ≤ T by omega]
      · simp [show (0 < b ∧ b ≤ T) ↔ b < T + 1 by omega]
  · rw [show clampSub a b θ = 0 from funext fun t ↦ by simp [clampSub]; omega]
    simp [dpObjV, hab, scaled1DObjective_def, temporalPenalty_zero_right hq]

private lemma dpObjV_nonneg {T : ℕ} {γBar q : ℝ} (hγ : 0 ≤ γBar) (hq : 0 ≤ q) (a b : ℕ)
    (θ : Fin (T + 1) → ℝ) : 0 ≤ dpObjV γBar q a b θ := by
  by_cases hb : b ≤ T + 1 <;> [exact dpObjV_eq_scaled_clamp hq hb θ ▸
    scaled1DObjective_nonneg hγ hq _; simp [dpObjV, hb]]
private lemma subproblemObjF_nonneg {T : ℕ} {q : ℝ} (hq : 0 ≤ q) (a b : ℕ)
    (θ : Fin (T + 1) → ℝ) : 0 ≤ subproblemObjF q a b θ :=
  dpObjV_zero_gamma q a b θ ▸ dpObjV_nonneg le_rfl hq a b θ
private lemma dpObjV_split_zero {T : ℕ} {γBar q : ℝ} (hq : 0 ≤ q) {a b : ℕ}
    {t : Fin (T + 1)} (hat : a ≤ (t : ℕ)) (htb : (t : ℕ) < b) (hb : b ≤ T + 1)
    {θ : Fin (T + 1) → ℝ} (hθt : θ t = 0) :
    dpObjV γBar q a b θ = dpObjV γBar q a (t : ℕ) θ + dpObjV γBar q ((t : ℕ) + 1) b θ := by
  rw [dpObjV_eq_scaled_clamp hq hb, dpObjV_eq_scaled_clamp hq (by omega),
    dpObjV_eq_scaled_clamp hq hb, scaled1DObjective_def, scaled1DObjective_def,
    scaled1DObjective_def, add_add_add_comm, ← mul_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  have hcl (x : Fin (T + 1)) :
      ((x : ℕ) ≤ (t : ℕ) → clampSub a b θ x = clampSub a (t : ℕ) θ x ∧
        clampSub ((t : ℕ) + 1) b θ x = 0) ∧
      ((t : ℕ) ≤ (x : ℕ) → clampSub a b θ x = clampSub ((t : ℕ) + 1) b θ x ∧
        clampSub a (t : ℕ) θ x = 0) := by
    by_cases hxt : (x : ℕ) = (t : ℕ); · obtain rfl := Fin.ext hxt; simp [clampSub, hθt]
    · constructor <;> intro _ <;> (simp only [clampSub]; constructor <;>
        (split_ifs <;> first | rfl | omega))
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hx : (x : ℕ) ≤ (t : ℕ)
    · rw [((hcl x).1 hx).1, ((hcl x).1 hx).2, temporalPenalty_zero_left_zero, add_zero]
    · rw [((hcl x).2 (by omega)).1, ((hcl x).2 (by omega)).2, temporalPenalty_zero_left_zero,
        zero_add]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_; by_cases hs : (s : ℕ) < (t : ℕ)
    · rw [((hcl s.succ).1 (by simp; omega)).1, ((hcl s.castSucc).1 (by simp; omega)).1,
        ((hcl s.succ).1 (by simp; omega)).2, ((hcl s.castSucc).1 (by simp; omega)).2, sub_self,
        temporalPenalty_zero_right hq, add_zero]
    · rw [((hcl s.succ).2 (by simp; omega)).1, ((hcl s.castSucc).2 (by simp; omega)).1,
        ((hcl s.succ).2 (by simp; omega)).2, ((hcl s.castSucc).2 (by simp; omega)).2, sub_self,
        temporalPenalty_zero_right hq, zero_add]

private def glueAtZero {T : ℕ} (t : Fin (T + 1)) (θ₁ θ₂ : Fin (T + 1) → ℝ) (s : Fin (T + 1)) : ℝ :=
  if (s : ℕ) < (t : ℕ) then θ₁ s else if s = t then 0 else θ₂ s
private lemma dpObjV_glueAtZero {T : ℕ} {γBar q : ℝ} (hq : 0 ≤ q) {a b : ℕ}
    {t : Fin (T + 1)} (hat : a ≤ (t : ℕ)) (htb : (t : ℕ) < b) (hb : b ≤ T + 1)
    (θ₁ θ₂ : Fin (T + 1) → ℝ) : dpObjV γBar q a b (glueAtZero t θ₁ θ₂) =
      dpObjV γBar q a (t : ℕ) θ₁ + dpObjV γBar q ((t : ℕ) + 1) b θ₂ := by
  rw [dpObjV_split_zero hq hat htb hb (by simp [glueAtZero]),
    dpObjV_eq_scaled_clamp hq (by omega), dpObjV_eq_scaled_clamp hq (by omega) θ₁,
    dpObjV_eq_scaled_clamp hq hb, dpObjV_eq_scaled_clamp hq hb θ₂]
  congr 2 <;> ext s <;> simp only [clampSub, glueAtZero]
  · split_ifs <;> first | rfl | omega
  · by_cases hst : s = t; · subst hst; simp
    · simp only [hst, ↓reduceIte]; split_ifs <;> first | rfl | omega
private lemma glueAtZero_feasible {T : ℕ} {ℓ u : Fin (T + 1) → ℝ} {a b : ℕ} {t : Fin (T + 1)}
    (h0 : ℓ t ≤ 0 ∧ 0 ≤ u t) {θ₁ θ₂ : Fin (T + 1) → ℝ} (h₁ : IsSubintervalFeasible ℓ u a (t : ℕ) θ₁)
    (h₂ : IsSubintervalFeasible ℓ u ((t : ℕ) + 1) b θ₂) :
    IsSubintervalFeasible ℓ u a b (glueAtZero t θ₁ θ₂) := fun s has hsb ↦ by
  simp only [glueAtZero]; split_ifs with hlt heq; · exact h₁ s has hlt
  · subst heq; exact h0
  · exact h₂ s (by have : (s : ℕ) ≠ (t : ℕ) := fun h ↦ heq (Fin.ext h); omega) hsb

/-- Optimal fixed-parameter value function $v(a, b)$ over `IsSubintervalFeasible ℓ u a b`. -/
noncomputable def dpValueV {T : ℕ} (γBar q : ℝ) (ℓ u : Fin (T + 1) → ℝ) (a b : ℕ) : ℝ :=
  if b ≤ T + 1 then sInf (dpObjV γBar q a b '' {θ | IsSubintervalFeasible ℓ u a b θ}) else 0

/-- Optimal pure-temporal value function $f(a, b)$ over `IsSubintervalFeasible ℓ u a b`. -/
noncomputable def subproblemValueF {T : ℕ} (q : ℝ) (ℓ u : Fin (T + 1) → ℝ) (a b : ℕ) : ℝ :=
  if b ≤ T + 1 then sInf (subproblemObjF q a b '' {θ | IsSubintervalFeasible ℓ u a b θ}) else 0

private lemma dpValueV_zero_gamma {T : ℕ} (q : ℝ) (ℓ u : Fin (T + 1) → ℝ) (a b : ℕ) :
    dpValueV 0 q ℓ u a b = subproblemValueF q ℓ u a b := by
  simp only [dpValueV, subproblemValueF, dpObjV_zero_gamma]
lemma dpValueV_of_le {T : ℕ} (γBar q : ℝ) (ℓ u : Fin (T + 1) → ℝ) {a b : ℕ} (h : b ≤ a) :
    dpValueV γBar q ℓ u a b = 0 := by
  have h0 : dpObjV (T := T) γBar q a b = fun _ ↦ 0 := funext fun _ ↦ by
    simp [dpObjV, show ¬a < b by omega]
  have hne : ({θ : Fin (T + 1) → ℝ | IsSubintervalFeasible ℓ u a b θ}).Nonempty :=
    ⟨0, fun _ _ _ ↦ by omega⟩
  simp [dpValueV, h0, hne.image_const]
lemma subproblemValueF_of_le {T : ℕ} (q : ℝ) (ℓ u : Fin (T + 1) → ℝ) {a b : ℕ} (h : b ≤ a) :
    subproblemValueF q ℓ u a b = 0 := by rw [← dpValueV_zero_gamma, dpValueV_of_le 0 q ℓ u h]
@[simp] lemma dpValueV_self {T : ℕ} (γBar q : ℝ) (ℓ u : Fin (T + 1) → ℝ) (a : ℕ) :
    dpValueV γBar q ℓ u a a = 0 := dpValueV_of_le γBar q ℓ u le_rfl
@[simp] lemma subproblemValueF_self {T : ℕ} (q : ℝ) (ℓ u : Fin (T + 1) → ℝ) (a : ℕ) :
    subproblemValueF q ℓ u a a = 0 := subproblemValueF_of_le q ℓ u le_rfl

lemma dpValueV_nonneg {T : ℕ} {γBar q : ℝ} (hγ : 0 ≤ γBar) (hq : 0 ≤ q)
    {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t : Fin (T + 1), ℓ t ≤ u t) (a b : ℕ) :
    0 ≤ dpValueV γBar q ℓ u a b := by
  simp only [dpValueV]; split_ifs
  · exact le_csInf ⟨dpObjV γBar q a b ℓ, ℓ, fun t _ _ ↦ ⟨le_rfl, hℓu t⟩, rfl⟩
      (by rintro _ ⟨θ, _, rfl⟩; exact dpObjV_nonneg hγ hq a b θ)
  · exact le_rfl
private lemma dpValueV_le_dpObjV {T : ℕ} {γBar q : ℝ} (hγ : 0 ≤ γBar) (hq : 0 ≤ q)
    {ℓ u : Fin (T + 1) → ℝ} {a b : ℕ} (hb : b ≤ T + 1) {θ : Fin (T + 1) → ℝ}
    (hθ : IsSubintervalFeasible ℓ u a b θ) : dpValueV γBar q ℓ u a b ≤ dpObjV γBar q a b θ := by
  simp only [dpValueV, hb, ↓reduceIte]
  exact csInf_le ⟨0, by rintro _ ⟨φ, _, rfl⟩; exact dpObjV_nonneg hγ hq a b φ⟩ ⟨θ, hθ, rfl⟩
private lemma ofReal_dpValueV_eq_iInf {T : ℕ} {γBar q : ℝ} (hγ : 0 ≤ γBar) (hq : 0 ≤ q)
    {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t : Fin (T + 1), ℓ t ≤ u t) {a b : ℕ} (hb : b ≤ T + 1) :
    ENNReal.ofReal (dpValueV γBar q ℓ u a b) =
      ⨅ (θ : Fin (T + 1) → ℝ) (_ : IsSubintervalFeasible ℓ u a b θ),
        ENNReal.ofReal (dpObjV γBar q a b θ) := by
  refine le_antisymm (le_iInf₂ fun θ hθ ↦ ENNReal.ofReal_le_ofReal (dpValueV_le_dpObjV hγ hq hb hθ))
    ?_
  have hM : (⨅ (θ : Fin (T + 1) → ℝ) (_ : IsSubintervalFeasible ℓ u a b θ),
      ENNReal.ofReal (dpObjV γBar q a b θ)) ≠ ⊤ :=
    ((iInf_le_of_le ℓ (iInf_le _ fun t _ _ ↦ ⟨le_rfl, hℓu t⟩)).trans_lt ENNReal.ofReal_lt_top).ne
  simp only [dpValueV, hb, ↓reduceIte]
  refine (ENNReal.ofReal_toReal hM).symm.trans_le (ENNReal.ofReal_le_ofReal
    (le_csInf ⟨dpObjV γBar q a b ℓ, ℓ, fun t _ _ ↦ ⟨le_rfl, hℓu t⟩, rfl⟩ ?_))
  rintro _ ⟨θ, hθ, rfl⟩
  exact ENNReal.toReal_le_of_le_ofReal (dpObjV_nonneg hγ hq a b θ) (iInf₂_le θ hθ)
private lemma dpObjV_zero_succ {T : ℕ} (γBar q : ℝ) (θ : Fin (T + 1) → ℝ) :
    dpObjV γBar q 0 (T + 1) θ = scaled1DObjective γBar q θ := by
  simp only [dpObjV, subproblemObjF, Nat.succ_pos T, le_rfl, and_self, ↓reduceIte, ↓reduceDIte,
    lt_irrefl, add_zero, scaled1DObjective_def]
  rw [Finset.filter_true_of_mem fun t : Fin (T + 1) ↦ fun _ ↦ ⟨Nat.zero_le _, t.isLt⟩,
    Finset.filter_true_of_mem fun s : Fin T ↦ fun _ ↦
      ⟨Nat.zero_le _, Nat.add_lt_add_right s.isLt 1⟩]

/-- Full-horizon DP value $v(0, T + 1)$ equals the infimum of `scaled1DObjective γBar q`. -/
theorem dpValueV_zero_succ_eq_sInf {T : ℕ} (γBar q : ℝ) (ℓ u : Fin (T + 1) → ℝ) :
    dpValueV γBar q ℓ u 0 (T + 1) =
      sInf (scaled1DObjective γBar q '' {θ : Fin (T + 1) → ℝ | IsIntervalFeasible ℓ u θ}) := by
  simp only [dpValueV, le_rfl, ↓reduceIte]; congr 1; ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, dpObjV_zero_succ]
  exact exists_congr fun θ ↦ and_congr_left fun _ ↦
    ⟨fun h t ↦ h t (Nat.zero_le _) t.isLt, fun h t _ _ ↦ h t⟩

/-- $v(0, T + 1)$ is the greatest lower bound of `scaled1DObjective γBar q` over `[ℓ, u]`. -/
theorem isGLB_dpValueV_zero_succ {T : ℕ} {γBar q : ℝ} (hγ : 0 ≤ γBar) (hq : 0 ≤ q)
    {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t : Fin (T + 1), ℓ t ≤ u t) :
    IsGLB (scaled1DObjective γBar q '' {θ : Fin (T + 1) → ℝ | IsIntervalFeasible ℓ u θ})
      (dpValueV γBar q ℓ u 0 (T + 1)) := by
  rw [dpValueV_zero_succ_eq_sInf]
  exact isGLB_csInf ⟨scaled1DObjective γBar q ℓ, ℓ, fun t ↦ ⟨le_rfl, hℓu t⟩, rfl⟩
    ⟨0, by rintro _ ⟨θ, _, rfl⟩; exact scaled1DObjective_nonneg hγ hq θ⟩

/-- Exact Bellman recursion for $v(a, b)$ ($0 \le a < b \le T + 1$, Lemma 1). -/
theorem dpValueV_eq_min_recursion {T : ℕ} {γBar q : ℝ} (hγ : 0 ≤ γBar) (hq : 0 ≤ q)
    {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t : Fin (T + 1), ℓ t ≤ u t)
    {a b : ℕ} (hab : a < b) (hb : b ≤ T + 1) :
    ENNReal.ofReal (dpValueV γBar q ℓ u a b) =
      min (ENNReal.ofReal (subproblemValueF q ℓ u a b + γBar * ((b - a : ℕ) : ℝ)))
        (⨅ (t : Fin (T + 1)) (_ : a ≤ (t : ℕ) ∧ (t : ℕ) < b) (_ : ℓ t ≤ 0 ∧ 0 ≤ u t),
          ENNReal.ofReal (dpValueV γBar q ℓ u a (t : ℕ) +
            dpValueV γBar q ℓ u ((t : ℕ) + 1) b)) := by
  refine le_antisymm (le_min ?_ (le_iInf fun t ↦ le_iInf fun ⟨hat, htb⟩ ↦ le_iInf fun h0 ↦ ?_)) ?_
  · rw [← dpValueV_zero_gamma, ENNReal.ofReal_add (dpValueV_nonneg le_rfl hq hℓu a b)
      (mul_nonneg hγ (Nat.cast_nonneg _)), ofReal_dpValueV_eq_iInf le_rfl hq hℓu hb,
      ofReal_dpValueV_eq_iInf hγ hq hℓu hb]
    simp_rw [ENNReal.iInf_add]; refine le_iInf₂ fun θ hθ ↦ iInf₂_le_of_le θ hθ ?_
    rw [← ENNReal.ofReal_add (dpObjV_nonneg le_rfl hq a b θ) (mul_nonneg hγ (Nat.cast_nonneg _)),
      dpObjV_zero_gamma]
    refine ENNReal.ofReal_le_ofReal ?_; simp only [dpObjV, hab, hb, and_self, ↓reduceIte]
    linarith [mul_le_mul_of_nonneg_left (sum_abs_filter_le (a := a) hb θ) hγ]
  · rw [ENNReal.ofReal_add (dpValueV_nonneg hγ hq hℓu a _) (dpValueV_nonneg hγ hq hℓu _ b),
      ofReal_dpValueV_eq_iInf (a := a) (b := (t : ℕ)) hγ hq hℓu (by omega),
      ofReal_dpValueV_eq_iInf (a := (t : ℕ) + 1) (b := b) hγ hq hℓu hb,
      ofReal_dpValueV_eq_iInf (a := a) (b := b) hγ hq hℓu hb]
    simp_rw [ENNReal.iInf_add, ENNReal.add_iInf]
    refine le_iInf₂ fun θ₁ hθ₁ ↦ le_iInf₂ fun θ₂ hθ₂ ↦ ?_
    rw [← ENNReal.ofReal_add (dpObjV_nonneg hγ hq a _ θ₁) (dpObjV_nonneg hγ hq _ b θ₂),
      ← dpObjV_glueAtZero hq hat htb hb θ₁ θ₂]
    exact iInf₂_le _ (glueAtZero_feasible h0 hθ₁ hθ₂)
  · rw [ofReal_dpValueV_eq_iInf hγ hq hℓu hb]; refine le_iInf₂ fun θ hθ ↦ ?_
    by_cases hex : ∃ t : Fin (T + 1), a ≤ (t : ℕ) ∧ (t : ℕ) < b ∧ θ t = 0
    · rcases hex with ⟨t, hat, htb, hθt⟩
      have htf : ℓ t ≤ 0 ∧ 0 ≤ u t := by simpa [hθt] using hθ t hat htb
      have hbd : a ≤ (t : ℕ) ∧ (t : ℕ) < b := ⟨hat, htb⟩
      refine inf_le_of_right_le ((iInf_le_of_le t (iInf_le_of_le hbd (iInf_le _ htf))).trans ?_)
      rw [dpObjV_split_zero (γBar := γBar) hq hat htb hb hθt]
      exact ENNReal.ofReal_le_ofReal (add_le_add
        (dpValueV_le_dpObjV hγ hq (by omega) fun s has hst ↦ hθ s has (lt_trans hst htb))
        (dpValueV_le_dpObjV hγ hq hb fun s hts hsb ↦ hθ s (hat.trans (Nat.le_of_succ_le hts)) hsb))
    · push Not at hex; refine inf_le_of_left_le (ENNReal.ofReal_le_ofReal ?_)
      have hf_le : subproblemValueF q ℓ u a b ≤ subproblemObjF q a b θ := by
        simpa [dpValueV_zero_gamma, dpObjV_zero_gamma] using dpValueV_le_dpObjV le_rfl hq hb hθ
      simp only [dpObjV, hab, hb, and_self, ↓reduceIte]; rw [sum_abs_filter_eq hb hex]; linarith

/-! #### Lemma 2: Bottom-up fixed-parameter DP table and cubic complexity -/

private lemma foldl_min_ennreal {α : Type*} (g : α → ENNReal) :
    ∀ (l : List α) (init : ENNReal), l.foldl (fun acc x ↦ min acc (g x)) init = init ⊓ ⨅ x ∈ l, g x
  | [], init => by simp
  | a :: tail, init => by
    rw [List.foldl_cons, foldl_min_ennreal g tail, inf_assoc]; congr 1
    refine le_antisymm (le_iInf₂ fun x hx ↦ ?_) (le_inf (iInf₂_le a List.mem_cons_self)
      (le_iInf₂ fun x hx ↦ iInf₂_le x (List.mem_cons_of_mem a hx)))
    rcases List.mem_cons.mp hx with rfl | hxt <;> [exact inf_le_left;
      exact inf_le_of_right_le (iInf₂_le x hxt)]
private lemma foldl_finRange_guard {m : ℕ} (P : Fin m → Prop) (g : Fin m → ENNReal)
    (init : ENNReal) : (List.finRange m).foldl (fun acc i ↦ min acc (sInf {x | P i ∧ x = g i}))
      init = init ⊓ ⨅ (i : Fin m) (_ : P i), g i := by
  have hgd (i : Fin m) : sInf {x : ENNReal | P i ∧ x = g i} = ⨅ (_ : P i), g i := by
    by_cases h : P i
    · rw [show {x | P i ∧ x = g i} = {g i} by ext x; simp [h]]; simp [h]
    · rw [show {x | P i ∧ x = g i} = ∅ by ext x; simp [h]]; simp [h]
  rw [foldl_min_ennreal]; congr 1; exact le_antisymm
    (le_iInf fun i ↦ (iInf₂_le i (List.mem_finRange i)).trans_eq (hgd i))
    (le_iInf₂ fun i _ ↦ (iInf_le _ i).trans_eq (hgd i).symm)

/-- Bottom-up dynamic programming algorithm computing $v(a, b)$ from `fTable`. -/
noncomputable def computeFixedDP (T : ℕ) (γBar : ℝ) (ℓ u : Fin (T + 1) → ℝ)
    (fTable : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ :=
  (Nat.rec (motive := fun _ ↦ ℕ → ℕ → ENNReal) (fun _ _ ↦ 0) (fun d V a₀ b₀ ↦
    if h : a₀ + (d + 1) = b₀ ∧ b₀ ≤ T + 1 then
      (List.finRange (d + 1)).foldl (fun acc (i : Fin (d + 1)) ↦
        min acc (sInf {x : ENNReal |
          (ℓ ⟨a₀ + (i : ℕ), by omega⟩ ≤ 0 ∧ 0 ≤ u ⟨a₀ + (i : ℕ), by omega⟩) ∧
            x = V a₀ (a₀ + (i : ℕ)) + V (a₀ + (i : ℕ) + 1) b₀}))
        (ENNReal.ofReal (fTable a₀ b₀ + γBar * ((d + 1 : ℕ) : ℝ)))
    else V a₀ b₀) (b - a) a b).toReal

/-- Exact number of candidate breakpoint comparisons across all $0 \le a < b \le T + 1$. -/
def fixedDPComparisons (T : ℕ) : ℕ := ∑ d : Fin (T + 1), ((T + 1 - (d : ℕ)) * ((d : ℕ) + 1))

/-- `computeFixedDP` computes $v(a, b)$ for all $a, b$ with $b \le T + 1$ (Lemma 2(i)). -/
theorem computeFixedDP_eq_dpValueV {T : ℕ} {γBar q : ℝ} (hγ : 0 ≤ γBar) (hq : 0 ≤ q)
    {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t : Fin (T + 1), ℓ t ≤ u t) {fTable : ℕ → ℕ → ℝ}
    (hf : ∀ a b : ℕ, a < b → b ≤ T + 1 → fTable a b = subproblemValueF q ℓ u a b)
    {a b : ℕ} (hb : b ≤ T + 1) :
    computeFixedDP T γBar ℓ u fTable a b = dpValueV γBar q ℓ u a b := by
  rw [computeFixedDP, ← ENNReal.toReal_ofReal (dpValueV_nonneg hγ hq hℓu a b)]
  refine congrArg ENNReal.toReal ?_
  generalize hd_eq : b - a = D; have hd : b - a ≤ D := hd_eq.le; clear hd_eq
  induction D generalizing a b with
  | zero => rw [dpValueV_of_le γBar q ℓ u (by omega), ENNReal.ofReal_zero]; rfl
  | succ d ih =>
    dsimp only; split_ifs with h
    · have hab₀ : a < b := by omega
      rw [foldl_finRange_guard
        (fun i : Fin (d + 1) ↦ ℓ ⟨a + (i : ℕ), by omega⟩ ≤ 0 ∧ 0 ≤ u ⟨a + (i : ℕ), by omega⟩),
        dpValueV_eq_min_recursion hγ hq hℓu hab₀ hb, hf a b hab₀ hb, show b - a = d + 1 by omega]
      congr 1; refine le_antisymm ?_ ?_
      · refine le_iInf fun t ↦ le_iInf fun ⟨hat, htb⟩ ↦ le_iInf fun h0 ↦ ?_
        let i : Fin (d + 1) := ⟨(t : ℕ) - a, by omega⟩
        have hti : a + (i : ℕ) = (t : ℕ) := by simp [i]; omega
        have hteq : (⟨a + (i : ℕ), by omega⟩ : Fin (T + 1)) = t := Fin.ext hti
        refine (iInf_le_of_le i (iInf_le _ (hteq.symm ▸ h0))).trans_eq ?_
        rw [ih (by omega) (by omega), ih hb (by omega), hti,
          ENNReal.ofReal_add (dpValueV_nonneg hγ hq hℓu _ _) (dpValueV_nonneg hγ hq hℓu _ _)]
      · refine le_iInf₂ fun i h0 ↦ ?_
        rw [ih (by omega) (by omega), ih hb (by omega),
          ← ENNReal.ofReal_add (dpValueV_nonneg hγ hq hℓu _ _) (dpValueV_nonneg hγ hq hℓu _ _)]
        have hbd : a ≤ a + (i : ℕ) ∧ a + (i : ℕ) < b := ⟨by omega, by omega⟩
        exact iInf_le_of_le ⟨a + (i : ℕ), by omega⟩ (iInf_le_of_le hbd (iInf_le _ h0))
    · exact ih hb (by omega)

/-- `computeFixedDP` performs at most $(T + 1)^3$ comparisons (Lemma 2(ii)). -/
theorem fixedDPComparisons_le (T : ℕ) : fixedDPComparisons T ≤ (T + 1) ^ 3 :=
  (Finset.sum_le_sum fun d _ ↦ Nat.mul_le_mul (Nat.sub_le _ _)
    (Nat.succ_le_of_lt d.isLt)).trans_eq <| by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

/-! ### Section 5.2: Parametric cardinality scheme for the entire solution path -/

/-- Optimal solutions of `IsScaled1DOptimal` ($\bar\gamma \ge 0$) are optimal for `(eq:optCard)`. -/
theorem isScaled1DOptimal_card_optimal {T : ℕ} {γBar q : ℝ} (hγ : 0 ≤ γBar)
    {ℓ u θHat : Fin (T + 1) → ℝ} (hopt : IsScaled1DOptimal γBar q ℓ u θHat)
    {θ : Fin (T + 1) → ℝ} (hfeas : IsIntervalFeasible ℓ u θ)
    (hcard : (∑ t, temporalPenalty 0 (θ t)) ≤ ∑ t, temporalPenalty 0 (θHat t)) :
    (∑ s : Fin T, temporalPenalty q (θHat s.succ - θHat s.castSucc)) ≤
      ∑ s : Fin T, temporalPenalty q (θ s.succ - θ s.castSucc) := by
  have h1 := hopt.2 θ hfeas; rw [scaled1DObjective_def, scaled1DObjective_def] at h1
  linarith [mul_le_mul_of_nonneg_left hcard hγ]

/-- Feasibility for the prefix cardinality-constrained subproblem $\nu(b, k)$ on $[0, b)$. -/
def IsCardSubintervalFeasible {T : ℕ} (ℓ u : Fin (T + 1) → ℝ) (b : ℕ) (k : ℤ)
    (θ : Fin (T + 1) → ℝ) : Prop := IsSubintervalFeasible ℓ u 0 b θ ∧
  (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ (t : ℕ) < b), temporalPenalty 0 (θ t)) ≤ (k : ℝ)
@[simp] lemma isCardSubintervalFeasible_iff {T : ℕ} {ℓ u : Fin (T + 1) → ℝ} {b : ℕ} {k : ℤ}
    {θ : Fin (T + 1) → ℝ} : IsCardSubintervalFeasible ℓ u b k θ ↔ IsSubintervalFeasible ℓ u 0 b θ ∧
      (∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ (t : ℕ) < b), temporalPenalty 0 (θ t)) ≤
        (k : ℝ) := Iff.rfl

/-- Cardinality-constrained value function $\nu(b, k) \in [0, \infty]$ on $[0, b)$. -/
noncomputable def paramValueNu {T : ℕ} (q : ℝ) (ℓ u : Fin (T + 1) → ℝ) (b : ℕ) (k : ℤ) : ENNReal :=
  if b ≤ T + 1 then
    ⨅ (θ : Fin (T + 1) → ℝ) (_ : IsCardSubintervalFeasible ℓ u b k θ),
      ENNReal.ofReal (subproblemObjF q 0 b θ)
  else ⊤

/-- When no trajectory satisfies `IsCardSubintervalFeasible ℓ u b k`, $\nu(b, k) = \top$. -/
theorem paramValueNu_eq_top_of_infeasible {T : ℕ} (q : ℝ) (ℓ u : Fin (T + 1) → ℝ) (b : ℕ) (k : ℤ)
    (hinfeas : ¬∃ θ, IsCardSubintervalFeasible ℓ u b k θ) : paramValueNu q ℓ u b k = ⊤ := by
  simp only [paramValueNu]; split_ifs <;>
    [exact iInf_eq_top.mpr fun θ ↦ iInf_eq_top.mpr fun h ↦ (hinfeas ⟨θ, h⟩).elim; rfl]

/-- For negative cardinality budgets $k < 0$, $\nu(b, k) = \top$. -/
theorem paramValueNu_of_neg {T : ℕ} (q : ℝ) (ℓ u : Fin (T + 1) → ℝ) (b : ℕ) {k : ℤ}
    (hk : k < 0) : paramValueNu q ℓ u b k = ⊤ :=
  paramValueNu_eq_top_of_infeasible q ℓ u b k fun ⟨θ, _, hle⟩ ↦ by
    have h0 : (0 : ℝ) ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ (t : ℕ) < b),
        temporalPenalty 0 (θ t) := Finset.sum_nonneg fun _ _ ↦ temporalPenalty_nonneg le_rfl _
    linarith [Int.cast_lt_zero (R := ℝ).mpr hk]

/-- At prefix $b = 0$, $\nu(0, k) = 0$ for every $k \ge 0$. -/
theorem paramValueNu_zero_of_nonneg {T : ℕ} (q : ℝ) (ℓ u : Fin (T + 1) → ℝ) {k : ℤ}
    (hk : 0 ≤ k) : paramValueNu q ℓ u 0 k = 0 := by
  simp only [paramValueNu, Nat.zero_le, ↓reduceIte]
  have hf : IsCardSubintervalFeasible ℓ u 0 k 0 :=
    ⟨fun _ _ h ↦ (Nat.not_lt_zero _ h).elim, by simp [hk]⟩
  exact le_antisymm ((iInf₂_le (0 : Fin (T + 1) → ℝ) hf).trans_eq (by simp [subproblemObjF])) bot_le

/-- Whenever $b \le T + 1$ and $b \le k$, $\nu(b, k) = \mathrm{ofReal}(f(0, b))$. -/
theorem paramValueNu_eq_ofReal_subproblemValueF {T : ℕ} {q : ℝ} (hq : 0 ≤ q)
    {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t : Fin (T + 1), ℓ t ≤ u t)
    {b : ℕ} (hb : b ≤ T + 1) {k : ℤ} (hbk : (b : ℤ) ≤ k) :
    paramValueNu q ℓ u b k = ENNReal.ofReal (subproblemValueF q ℓ u 0 b) := by
  rw [← dpValueV_zero_gamma, ofReal_dpValueV_eq_iInf le_rfl hq hℓu hb]
  simp only [paramValueNu, hb, ↓reduceIte, dpObjV_zero_gamma]
  refine iInf_congr fun θ ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
  simp only [isCardSubintervalFeasible_iff, and_iff_left_iff_imp]; intro _
  have hle := sum_abs_filter_le (T := T) (a := 0) hb θ
  simp only [Nat.zero_le, true_and, Nat.sub_zero] at hle; exact hle.trans (by exact_mod_cast hbk)

/-- Parametric solution-path identity across all $\bar\gamma \ge 0$. -/
theorem ofReal_dpValueV_zero_succ_eq_iInf_paramValueNu {T : ℕ} {γBar q : ℝ}
    (hγ : 0 ≤ γBar) (hq : 0 ≤ q) {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t : Fin (T + 1), ℓ t ≤ u t) :
    ENNReal.ofReal (dpValueV γBar q ℓ u 0 (T + 1)) =
      ⨅ k : Fin (T + 2),
        (ENNReal.ofReal (γBar * (k : ℝ)) + paramValueNu q ℓ u (T + 1) (k : ℤ)) := by
  have huniv : (Finset.univ.filter fun t : Fin (T + 1) ↦ (t : ℕ) < T + 1) = Finset.univ :=
    Finset.filter_true_of_mem fun t _ ↦ t.isLt
  have hf0 (θ : Fin (T + 1) → ℝ) :
      subproblemObjF q 0 (T + 1) θ = ∑ s : Fin T, temporalPenalty q (θ s.succ - θ s.castSucc) := by
    simpa [dpObjV_zero_gamma, scaled1DObjective_def] using dpObjV_zero_succ 0 q θ
  refine le_antisymm (le_iInf fun k ↦ ?_) ?_
  · simp only [paramValueNu, le_rfl, ↓reduceIte]; simp_rw [ENNReal.add_iInf]
    refine le_iInf₂ fun θ ⟨hf, hcd⟩ ↦ ?_; rw [huniv] at hcd
    have hv := (isGLB_dpValueV_zero_succ hγ hq hℓu).1 ⟨θ, fun t ↦ hf t (Nat.zero_le _) t.isLt, rfl⟩
    rw [← ENNReal.ofReal_add (mul_nonneg hγ (Nat.cast_nonneg _)) (subproblemObjF_nonneg hq 0 _ θ)]
    refine ENNReal.ofReal_le_ofReal (hv.trans ?_); rw [scaled1DObjective_def, hf0]
    linarith [mul_le_mul_of_nonneg_left (hcd.trans_eq (Int.cast_natCast (k : ℕ))) hγ]
  · rw [ofReal_dpValueV_eq_iInf hγ hq hℓu le_rfl]; refine le_iInf₂ fun θ hθ ↦ ?_
    let k₀ : ℕ := Set.ncard (Function.support θ)
    have hk₀ : k₀ ≤ T + 1 := (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq <| by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    let kFin : Fin (T + 2) := ⟨k₀, Nat.lt_succ_of_le hk₀⟩
    have hsum := sum_temporalPenalty_zero_eq_ncard_support θ
    have hcfeas : IsCardSubintervalFeasible ℓ u (T + 1) (kFin : ℤ) θ :=
      ⟨hθ, by rw [huniv, hsum]; exact le_of_eq (by simp [kFin, k₀])⟩
    have hnu : paramValueNu q ℓ u (T + 1) (kFin : ℤ) ≤
        ENNReal.ofReal (subproblemObjF q 0 (T + 1) θ) := by
      simp only [paramValueNu, le_rfl, ↓reduceIte]; exact iInf₂_le θ hcfeas
    refine (iInf_le _ kFin).trans ((add_le_add le_rfl hnu).trans_eq ?_)
    change ENNReal.ofReal (γBar * (k₀ : ℝ)) + _ = _
    rw [← ENNReal.ofReal_add (mul_nonneg hγ (Nat.cast_nonneg _)) (subproblemObjF_nonneg hq 0 _ θ),
      dpObjV_zero_succ, scaled1DObjective_def, hsum, hf0]

/-! #### Lemma 3: Parametric Bellman recursion -/

/-- Parametric Bellman recursion ($0 \le k < b \le T + 1$, Lemma 3). -/
theorem paramValueNu_eq_iInf_recursion {T : ℕ} {q : ℝ} (hq : 0 ≤ q)
    {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t : Fin (T + 1), ℓ t ≤ u t)
    {k b : ℕ} (hkb : k < b) (hb : b ≤ T + 1) :
    paramValueNu q ℓ u b (k : ℤ) =
      ⨅ (t : Fin (T + 1)) (_ : (t : ℕ) < b) (_ : ℓ t ≤ 0 ∧ 0 ≤ u t),
        (paramValueNu q ℓ u (t : ℕ) ((k : ℤ) - ((b : ℤ) - (t : ℤ) - 1)) +
          ENNReal.ofReal (subproblemValueF q ℓ u ((t : ℕ) + 1) b)) := by
  classical
  have hsp (t : Fin (T + 1)) (htb : (t : ℕ) < b) (φ : Fin (T + 1) → ℝ) (hφ : φ t = 0) :
      (∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ (s : ℕ) < b), temporalPenalty 0 (φ s)) =
        (∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ (s : ℕ) < (t : ℕ)),
          temporalPenalty 0 (φ s)) +
        ∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ (t : ℕ) + 1 ≤ (s : ℕ) ∧ (s : ℕ) < b),
          temporalPenalty 0 (φ s) := by
    simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hst : s = t; · subst hst; simp [htb, hφ]
    · have : (s : ℕ) ≠ (t : ℕ) := fun h ↦ hst (Fin.ext h); split_ifs <;> first | omega | ring
  have hcast (t : Fin (T + 1)) (htb : (t : ℕ) < b) :
      (((k : ℤ) - ((b : ℤ) - (t : ℤ) - 1) : ℤ) : ℝ) + ((b - ((t : ℕ) + 1) : ℕ) : ℝ) =
        ((k : ℤ) : ℝ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  refine le_antisymm (le_iInf fun t ↦ le_iInf fun htb ↦ le_iInf fun h0 ↦ ?_) ?_
  · rw [← dpValueV_zero_gamma, ofReal_dpValueV_eq_iInf le_rfl hq hℓu hb]
    simp only [paramValueNu, show (t : ℕ) ≤ T + 1 by omega, hb, ↓reduceIte, dpObjV_zero_gamma]
    simp_rw [ENNReal.iInf_add, ENNReal.add_iInf]
    refine le_iInf₂ fun θ₁ ⟨hf₁, hc₁⟩ ↦ le_iInf₂ fun θ₂ hf₂ ↦ ?_
    let g := glueAtZero t θ₁ θ₂
    have hl : (∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ (s : ℕ) < (t : ℕ)),
        temporalPenalty 0 (g s)) =
        ∑ s ∈ Finset.univ.filter (fun s : Fin (T + 1) ↦ (s : ℕ) < (t : ℕ)),
          temporalPenalty 0 (θ₁ s) := Finset.sum_congr rfl fun s hs ↦ by
      simp only [Finset.mem_filter] at hs; simp [g, glueAtZero, hs.2]
    have hgc : IsCardSubintervalFeasible ℓ u b (k : ℤ) g := ⟨glueAtZero_feasible h0 hf₁ hf₂, by
      linarith [hsp t htb g (by simp [g, glueAtZero]), hl,
        sum_abs_filter_le (a := (t : ℕ) + 1) hb g, hcast t htb]⟩
    have hgo := dpObjV_glueAtZero (γBar := 0) hq (Nat.zero_le _) htb hb θ₁ θ₂
    simp only [dpObjV_zero_gamma] at hgo
    rw [← ENNReal.ofReal_add (subproblemObjF_nonneg hq 0 _ θ₁) (subproblemObjF_nonneg hq _ b θ₂),
      ← hgo]
    exact iInf₂_le g hgc
  · simp only [paramValueNu, hb, ↓reduceIte]; refine le_iInf₂ fun θ ⟨hfeas, hcard⟩ ↦ ?_
    let Z := Finset.univ.filter fun s : Fin (T + 1) ↦ (s : ℕ) < b ∧ θ s = 0
    have hZ : Z.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hb_eq := sum_abs_filter_eq (T := T) (a := 0) hb (θ := θ) fun s _ hsb hz ↦
        Finset.notMem_empty s (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsb, hz⟩)
      simp only [Nat.zero_le, true_and, Nat.sub_zero] at hb_eq
      linarith [show ((k : ℤ) : ℝ) < (b : ℝ) by exact_mod_cast hkb]
    let tBar : Fin (T + 1) := Z.max' hZ
    have htBar_p : (tBar : ℕ) < b ∧ θ tBar = 0 := (Finset.mem_filter.mp (Finset.max'_mem Z hZ)).2
    have htBar_f : ℓ tBar ≤ 0 ∧ 0 ≤ u tBar := by
      have h := hfeas tBar (Nat.zero_le _) htBar_p.1; rwa [htBar_p.2] at h
    have htail := sum_abs_filter_eq (a := (tBar : ℕ) + 1) hb (θ := θ) fun s _ hsb hz ↦
      absurd (Fin.le_def.mp (Finset.le_max' Z s
        (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hsb, hz⟩))) (by omega)
    have hpref : IsCardSubintervalFeasible ℓ u (tBar : ℕ)
        ((k : ℤ) - ((b : ℤ) - (tBar : ℤ) - 1)) θ :=
      ⟨fun s _ hs ↦ hfeas s (Nat.zero_le _) (by omega),
        by linarith [hsp tBar htBar_p.1 θ htBar_p.2, hcast tBar htBar_p.1]⟩
    have hnu : paramValueNu q ℓ u (tBar : ℕ) ((k : ℤ) - ((b : ℤ) - (tBar : ℤ) - 1)) ≤
        ENNReal.ofReal (subproblemObjF q 0 (tBar : ℕ) θ) := by
      simp only [paramValueNu, show (tBar : ℕ) ≤ T + 1 by omega, ↓reduceIte]; exact iInf₂_le θ hpref
    have hf_le : ENNReal.ofReal (subproblemValueF q ℓ u ((tBar : ℕ) + 1) b) ≤
        ENNReal.ofReal (subproblemObjF q ((tBar : ℕ) + 1) b θ) :=
      ENNReal.ofReal_le_ofReal (by
        simpa [dpValueV_zero_gamma, dpObjV_zero_gamma] using
          dpValueV_le_dpObjV le_rfl hq hb fun s _ hsb ↦ hfeas s (Nat.zero_le _) hsb)
    refine (iInf_le_of_le tBar (iInf_le_of_le htBar_p.1 (iInf_le _ htBar_f))).trans
      ((add_le_add hnu hf_le).trans_eq ?_)
    have hsp_obj := dpObjV_split_zero (γBar := 0) hq (Nat.zero_le _) htBar_p.1 hb htBar_p.2
    simp only [dpObjV_zero_gamma] at hsp_obj
    rw [← ENNReal.ofReal_add (subproblemObjF_nonneg hq 0 _ θ) (subproblemObjF_nonneg hq _ b θ),
      ← hsp_obj]

/-! #### Lemma 4: Parametric DP table, solution-path evaluator, and cubic complexity -/

/-- Bottom-up parametric dynamic programming algorithm computing $\nu(b, k)$ from `fTable`. -/
noncomputable def computeParametricDP (T : ℕ) (ℓ u : Fin (T + 1) → ℝ)
    (fTable : ℕ → ℕ → ℝ) (b : ℕ) (k : ℤ) : ENNReal :=
  Nat.rec (motive := fun _ ↦ ℕ → ℤ → ENNReal)
    (fun b' k' ↦ if b' = 0 ∧ 0 ≤ k' then 0 else ⊤) (fun b₀ ν b' k' ↦
      if hb : b' = b₀ + 1 ∧ b' ≤ T + 1 then
        if k' < 0 then ⊤
        else if (b' : ℤ) ≤ k' then ENNReal.ofReal (fTable 0 b')
        else (List.finRange (b₀ + 1)).foldl (fun acc (i : Fin (b₀ + 1)) ↦
          min acc (sInf {x : ENNReal |
            (ℓ ⟨(i : ℕ), by omega⟩ ≤ 0 ∧ 0 ≤ u ⟨(i : ℕ), by omega⟩) ∧
              x = ν (i : ℕ) (k' - ((b' : ℤ) - ((i : ℕ) : ℤ) - 1)) +
                if (i : ℕ) + 1 < b' then ENNReal.ofReal (fTable ((i : ℕ) + 1) b') else 0})) ⊤
      else ν b' k') (min b (T + 1)) b k

/-- Evaluates the optimal objective value of the scaled 1D problem at any $\bar\gamma \ge 0$. -/
noncomputable def evalParametricPath (T : ℕ) (γBar : ℝ) (ℓ u : Fin (T + 1) → ℝ)
    (fTable : ℕ → ℕ → ℝ) : ENNReal :=
  (List.finRange (T + 2)).foldl (fun acc (k : Fin (T + 2)) ↦
    min acc (ENNReal.ofReal (γBar * (k : ℝ)) + computeParametricDP T ℓ u fTable (T + 1) (k : ℤ))) ⊤

/-- Candidate breakpoint comparisons across $1 \le b \le T + 1$ and $0 \le k < b$. -/
def parametricDPComparisons (T : ℕ) : ℕ := ∑ b : Fin (T + 1), (((b : ℕ) + 1) * ((b : ℕ) + 1))

/-- `computeParametricDP` agrees with $\nu(b, k)$ for all $b \le T + 1$ and $k \in \mathbb{Z}$. -/
theorem computeParametricDP_eq_paramValueNu {T : ℕ} {q : ℝ} (hq : 0 ≤ q)
    {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t : Fin (T + 1), ℓ t ≤ u t) {fTable : ℕ → ℕ → ℝ}
    (hf : ∀ a b : ℕ, a < b → b ≤ T + 1 → fTable a b = subproblemValueF q ℓ u a b)
    {b : ℕ} (hb : b ≤ T + 1) (k : ℤ) :
    computeParametricDP T ℓ u fTable b k = paramValueNu q ℓ u b k := by
  rw [computeParametricDP]; generalize hB_eq : min b (T + 1) = B
  have hBT : B ≤ T + 1 := by omega
  have hbB : b ≤ B := by omega
  clear hB_eq hb; induction B generalizing b k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hbB
    change (if 0 = 0 ∧ 0 ≤ k then (0 : ENNReal) else ⊤) = _; split_ifs with hk
    · exact (paramValueNu_zero_of_nonneg q ℓ u hk.2).symm
    · exact (paramValueNu_of_neg q ℓ u 0 (by omega)).symm
  | succ b₀ ih =>
    dsimp only; split_ifs with h hkneg hbk
    · exact (paramValueNu_of_neg q ℓ u b hkneg).symm
    · obtain ⟨rfl, _⟩ := h
      rw [hf 0 (b₀ + 1) (Nat.succ_pos b₀) hBT,
        paramValueNu_eq_ofReal_subproblemValueF hq hℓu hBT hbk]
    · obtain ⟨rfl, _⟩ := h
      have hk_eq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
      have hrec := paramValueNu_eq_iInf_recursion hq hℓu (k := k.toNat) (by omega) hBT
      rw [hk_eq] at hrec; rw [hrec, foldl_finRange_guard
        (fun i : Fin (b₀ + 1) ↦ ℓ ⟨(i : ℕ), by omega⟩ ≤ 0 ∧ 0 ≤ u ⟨(i : ℕ), by omega⟩), top_inf_eq]
      have hf_step (m : ℕ) :
          (if m + 1 < b₀ + 1 then ENNReal.ofReal (fTable (m + 1) (b₀ + 1)) else 0) =
            ENNReal.ofReal (subproblemValueF q ℓ u (m + 1) (b₀ + 1)) := by
        by_cases hm1 : m + 1 < b₀ + 1; · simp [hm1, hf (m + 1) (b₀ + 1) hm1 hBT]
        · simp only [hm1, ↓reduceIte]; rw [subproblemValueF_of_le q ℓ u (by omega),
            ENNReal.ofReal_zero]
      refine le_antisymm ?_ ?_
      · refine le_iInf fun t ↦ le_iInf fun htb ↦ le_iInf fun h0 ↦ ?_
        let i : Fin (b₀ + 1) := ⟨(t : ℕ), htb⟩
        have hteq : (⟨(i : ℕ), by omega⟩ : Fin (T + 1)) = t := Fin.ext rfl
        refine (iInf_le_of_le i (iInf_le _ (hteq.symm ▸ h0))).trans_eq ?_
        rw [ih _ (by omega) (by omega), hf_step (t : ℕ)]
      · refine le_iInf₂ fun i h0 ↦ ?_
        rw [ih _ (by omega) (by omega), hf_step (i : ℕ)]
        exact iInf_le_of_le ⟨(i : ℕ), by omega⟩ (iInf_le_of_le i.isLt (iInf_le _ h0))
    · exact ih k (by omega) (by omega)

/-- `evalParametricPath` recovers $v(0, T + 1)$ for every parameter $\bar\gamma \ge 0$. -/
theorem evalParametricPath_eq_ofReal_dpValueV {T : ℕ} {γBar q : ℝ} (hγ : 0 ≤ γBar) (hq : 0 ≤ q)
    {ℓ u : Fin (T + 1) → ℝ} (hℓu : ∀ t : Fin (T + 1), ℓ t ≤ u t) {fTable : ℕ → ℕ → ℝ}
    (hf : ∀ a b : ℕ, a < b → b ≤ T + 1 → fTable a b = subproblemValueF q ℓ u a b) :
    evalParametricPath T γBar ℓ u fTable = ENNReal.ofReal (dpValueV γBar q ℓ u 0 (T + 1)) := by
  rw [evalParametricPath, foldl_min_ennreal, top_inf_eq,
    ofReal_dpValueV_zero_succ_eq_iInf_paramValueNu hγ hq hℓu]
  exact le_antisymm
    (le_iInf fun k ↦ (iInf₂_le k (List.mem_finRange k)).trans_eq
      (by rw [computeParametricDP_eq_paramValueNu hq hℓu hf le_rfl (k : ℤ)]))
    (le_iInf₂ fun k _ ↦ by
      rw [computeParametricDP_eq_paramValueNu hq hℓu hf le_rfl (k : ℤ)]; exact iInf_le _ k)

/-- `computeParametricDP` performs at most $(T + 1)^3$ candidate breakpoint comparisons. -/
theorem parametricDPComparisons_le (T : ℕ) : parametricDPComparisons T ≤ (T + 1) ^ 3 :=
  (Finset.sum_le_sum fun b _ ↦ Nat.mul_le_mul (Nat.succ_le_of_lt b.isLt)
    (Nat.succ_le_of_lt b.isLt)).trans_eq <| by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

end Papers.arxiv_2307_13750
