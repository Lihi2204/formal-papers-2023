module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eran Malach, "Auto-Regressive Next-Token
   Predictors are Universal Learners", arXiv:2309.06979, https://arxiv.org/abs/2309.06979.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.Defs
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.MachineLearning.PACLearning.Realizable
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Auto-Regressive Next-Token Predictors: Core Definitions

Core definitions and basic API for the theoretical framework of Eran Malach,
*"Auto-Regressive Next-Token Predictors are Universal Learners"* (`arXiv:2309.06979`, Section 3).

## Main definitions

- `ARFunction`, `ARHypothesisClass`: deterministic auto-regressive functions
  `X × Z → D` (Section 3.1, `main.tex:753-754`).
- `prefixVec`, `prefixList`, `arRestrict`, `arProductClass`, `arInfProductClass`, `arAssemble`,
  `arAssembleInf`: prefix extraction and product decomposition `H = H₁ × ⋯ × H_T`
  (`main.tex:754, 764`).
- `arRollout`, `arOutput`, `arTrace`: recursive auto-regressive generation `h^(t)(x)`
  (`main.tex:789`).
- `arError`, `IsARRealizableByFun`, `IsARRealizableBy`, `arRealizableDistributions`,
  `arRealizableMeasure`: AR teacher-forcing error and realizable token-sequence distributions
  (`main.tex:754-758`).
- `IsARLearnerFor`, `IsProperARLearnerFor`, `IsARLearnable`, `IsARLearnableWith`,
  `IsProperARLearnableWith`: AR learnability and sample complexity (Definition 3.2,
  `main.tex:756-760`).
- `argmaxToken`, `linearScore`, `linearPredictor`, `LinearPredictorClass`, `LinearARClass`,
  `oneHotEmbedding`: linear next-token predictors `H^Lin_t` and `H^Lin` (Definition 3.4,
  `main.tex:778-781`).
- `ARComputes`, `AREpsApproximates`: exact computation and `ε`-approximation by an AR hypothesis
  (Definition 3.5 / `def:target_approx`, `main.tex:792-795`).
- `ComputesInSteps`, `HasLengthComplexity`, `ApproxInSteps`, `HasApproxLengthComplexity`:
  length complexity of computing or approximating a concept class (Definition 3.10,
  `main.tex:846-848`).
- `ParityClass`, `BoundedParityClass`, `BoundedParityARClass`: parity classes `P_n`, `P_{m,k}`,
  and `H^(k)` (Section 3.3, `main.tex:859-875`).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2309_06979

open Cslib.MachineLearning.PACLearning

/-! ### Auto-Regressive Functions, Prefixes, and Product Classes -/

section Core

variable {D : Type*} {n : ℕ}

/-- An Auto-Regressive (AR) function maps a context `x : Fin n → D` of `n` tokens and a
variable-length generated prefix `z : List D` to the next token in `D` (`main.tex:753`). -/
abbrev ARFunction (D : Type*) (n : ℕ) := (Fin n → D) × List D → D

/-- An AR hypothesis class is a set of AR functions (`main.tex:754`). -/
abbrev ARHypothesisClass (D : Type*) (n : ℕ) := Set (ARFunction D n)

/-- The prefix of length `t.val` of a token sequence `z : Fin T → D`, corresponding to `z_{<t}`
in 1-indexed notation (`main.tex:754`). -/
def prefixVec {T : ℕ} (z : Fin T → D) (t : Fin T) : Fin t.val → D :=
  fun i ↦ z ⟨i.val, lt_trans i.isLt t.isLt⟩

/-- Coordinate evaluation of `prefixVec`. -/
theorem prefixVec_apply {T : ℕ} (z : Fin T → D) (t : Fin T) (i : Fin t.val) :
    prefixVec z t i = z ⟨i.val, lt_trans i.isLt t.isLt⟩ := by
  rfl

/-- The list representation of the prefix `z_{<t}` of length `t.val`. -/
def prefixList {T : ℕ} (z : Fin T → D) (t : Fin T) : List D :=
  List.ofFn (prefixVec z t)

@[simp]
theorem length_prefixList {T : ℕ} (z : Fin T → D) (t : Fin T) :
    (prefixList z t).length = t.val := by
  simp [prefixList]

@[simp]
theorem getElem_prefixList {T : ℕ} (z : Fin T → D) (t : Fin T) (i : ℕ)
    (hi : i < (prefixList z t).length) :
    (prefixList z t)[i] = z ⟨i, lt_trans (by simpa using hi) t.isLt⟩ := by
  simp [prefixList, prefixVec]

/-- The length-`0` prefix of any sequence is the empty list. -/
@[simp]
theorem prefixList_zero {T : ℕ} (z : Fin T → D) (hT : 0 < T) :
    prefixList z ⟨0, hT⟩ = [] := by
  simp [prefixList]

/-- Restrict an AR function `h` to prefixes of exact length `t`, yielding a classifier on
`(Fin n → D) × (Fin t → D)` (`main.tex:764`). -/
def arRestrict (h : ARFunction D n) (t : ℕ) : (Fin n → D) × (Fin t → D) → D :=
  fun p ↦ h (p.1, List.ofFn p.2)

/-- Evaluation of `arRestrict` on a context-prefix pair. -/
theorem arRestrict_apply (h : ARFunction D n) (t : ℕ) (x : Fin n → D) (z : Fin t → D) :
    arRestrict h t (x, z) = h (x, List.ofFn z) := by
  rfl

/-- Evaluating `arRestrict h t.val` on `prefixVec z t` matches evaluating `h` on
`prefixList z t`. -/
theorem arRestrict_prefixVec (h : ARFunction D n) {T : ℕ} (x : Fin n → D) (z : Fin T → D)
    (t : Fin T) :
    arRestrict h t.val (x, prefixVec z t) = h (x, prefixList z t) := by
  rfl

/-- The finite-horizon product AR hypothesis class `H₁ × ⋯ × H_T` (`main.tex:764`). An AR
function belongs to `arProductClass H` iff its restriction to length `t` lies in `H t` for every
`t : Fin T`. -/
def arProductClass {T : ℕ}
    (H : ∀ t : Fin T, ConceptClass ((Fin n → D) × (Fin t.val → D)) D) :
    ARHypothesisClass D n :=
  {h | ∀ t : Fin T, arRestrict h t.val ∈ H t}

/-- Membership characterization for `arProductClass`. -/
theorem mem_arProductClass {T : ℕ}
    {H : ∀ t : Fin T, ConceptClass ((Fin n → D) × (Fin t.val → D)) D}
    {h : ARFunction D n} :
    h ∈ arProductClass H ↔ ∀ t : Fin T, arRestrict h t.val ∈ H t := by
  rfl

/-- The infinite product AR hypothesis class `H₁ × H₂ × ⋯` (`main.tex:764`). An AR function
belongs to `arInfProductClass H` iff its restriction to length `t` lies in `H t` for every
`t : ℕ`. -/
def arInfProductClass
    (H : ∀ t : ℕ, ConceptClass ((Fin n → D) × (Fin t → D)) D) :
    ARHypothesisClass D n :=
  {h | ∀ t : ℕ, arRestrict h t ∈ H t}

/-- Membership characterization for `arInfProductClass`. -/
theorem mem_arInfProductClass
    {H : ∀ t : ℕ, ConceptClass ((Fin n → D) × (Fin t → D)) D}
    {h : ARFunction D n} :
    h ∈ arInfProductClass H ↔ ∀ t : ℕ, arRestrict h t ∈ H t := by
  rfl

/-- Assemble a finite family of step classifiers `(h₀, …, h_{T-1})` into an AR function, using a
fallback token `d₀` for prefixes of length `≥ T`. -/
def arAssemble {T : ℕ} (d₀ : D)
    (hs : ∀ t : Fin T, (Fin n → D) × (Fin t.val → D) → D) : ARFunction D n :=
  fun p ↦
    if hlen : p.2.length < T then
      hs ⟨p.2.length, hlen⟩ (p.1, fun i ↦ p.2[i.val])
    else
      d₀

private theorem apply_step_of_length_eq {T : ℕ}
    (hs : ∀ t : Fin T, (Fin n → D) × (Fin t.val → D) → D)
    (x : Fin n → D) (l : List D) (t : Fin T) (hl : l.length = t.val) (z : Fin t.val → D)
    (hz : ∀ i : Fin t.val, l[i.val]'(hl.symm ▸ i.isLt) = z i) :
    hs ⟨l.length, hl.symm ▸ t.isLt⟩ (x, fun i ↦ l[i.val]) = hs t (x, z) := by
  rcases t with ⟨tval, ht⟩
  dsimp only at hl hz ⊢
  subst hl
  congr 1
  exact Prod.ext rfl (funext hz)

@[simp]
theorem arRestrict_arAssemble {T : ℕ} (d₀ : D)
    (hs : ∀ t : Fin T, (Fin n → D) × (Fin t.val → D) → D) (t : Fin T) :
    arRestrict (arAssemble d₀ hs) t.val = hs t := by
  ext ⟨x, z⟩
  simp only [arRestrict, arAssemble, List.length_ofFn, t.isLt, dite_true]
  exact apply_step_of_length_eq hs x (List.ofFn z) t (List.length_ofFn (f := z)) z
    fun i ↦ List.getElem_ofFn (f := z) (i := i.val) (by simp)

/-- Assembling step classifiers from `H t` yields an element of `arProductClass H`. -/
theorem arAssemble_mem_arProductClass {T : ℕ} (d₀ : D)
    {H : ∀ t : Fin T, ConceptClass ((Fin n → D) × (Fin t.val → D)) D}
    {hs : ∀ t : Fin T, (Fin n → D) × (Fin t.val → D) → D}
    (hmem : ∀ t : Fin T, hs t ∈ H t) :
    arAssemble d₀ hs ∈ arProductClass H := by
  intro t
  rw [arRestrict_arAssemble]
  exact hmem t

/-- Assemble an infinite family of step classifiers `hs : ∀ t, (Fin n → D) × (Fin t → D) → D`
into an AR function. -/
def arAssembleInf (hs : ∀ t : ℕ, (Fin n → D) × (Fin t → D) → D) : ARFunction D n :=
  fun p ↦ hs p.2.length (p.1, fun i ↦ p.2[i.val])

private theorem apply_inf_of_length_eq
    (hs : ∀ t : ℕ, (Fin n → D) × (Fin t → D) → D)
    (x : Fin n → D) (l : List D) (t : ℕ) (hl : l.length = t) (z : Fin t → D)
    (hz : ∀ i : Fin t, l[i.val]'(hl.symm ▸ i.isLt) = z i) :
    hs l.length (x, fun i ↦ l[i.val]) = hs t (x, z) := by
  subst hl
  congr 1
  exact Prod.ext rfl (funext hz)

@[simp]
theorem arRestrict_arAssembleInf (hs : ∀ t : ℕ, (Fin n → D) × (Fin t → D) → D) (t : ℕ) :
    arRestrict (arAssembleInf hs) t = hs t := by
  ext ⟨x, z⟩
  exact apply_inf_of_length_eq hs x (List.ofFn z) t (List.length_ofFn (f := z)) z
    fun i ↦ List.getElem_ofFn (f := z) (i := i.val) (by simp)

/-- Assembling an infinite family of step classifiers from `H t` yields an element of
`arInfProductClass H`. -/
theorem arAssembleInf_mem_arInfProductClass
    {H : ∀ t : ℕ, ConceptClass ((Fin n → D) × (Fin t → D)) D}
    {hs : ∀ t : ℕ, (Fin n → D) × (Fin t → D) → D}
    (hmem : ∀ t : ℕ, hs t ∈ H t) :
    arAssembleInf hs ∈ arInfProductClass H := by
  intro t
  rw [arRestrict_arAssembleInf]
  exact hmem t

/-! ### Auto-Regressive Generation (`h^(t)(x)`) -/

/-- The list of the first `t` tokens generated auto-regressively by `h` starting from context
`x` (`main.tex:789`). -/
def arRollout (h : ARFunction D n) (x : Fin n → D) : ℕ → List D
  | 0 => []
  | t + 1 => arRollout h x t ++ [h (x, arRollout h x t)]

@[simp]
theorem arRollout_zero (h : ARFunction D n) (x : Fin n → D) :
    arRollout h x 0 = [] := by
  rfl

@[simp]
theorem arRollout_succ (h : ARFunction D n) (x : Fin n → D) (t : ℕ) :
    arRollout h x (t + 1) = arRollout h x t ++ [h (x, arRollout h x t)] := by
  rfl

@[simp]
theorem length_arRollout (h : ARFunction D n) (x : Fin n → D) (t : ℕ) :
    (arRollout h x t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Reading an index `k < t` from `arRollout h x (t + 1)` gives the same token as in
`arRollout h x t`. -/
theorem getElem_arRollout_succ_lt (h : ARFunction D n) (x : Fin n → D) (t k : ℕ) (hk : k < t) :
    (arRollout h x (t + 1))[k]'(by rw [length_arRollout]; omega) =
      (arRollout h x t)[k]'(by rw [length_arRollout]; exact hk) := by
  simp only [arRollout_succ]
  exact List.getElem_append_left (by rw [length_arRollout]; exact hk)

/-- Reading the last index `t` from `arRollout h x (t + 1)` gives `h (x, arRollout h x t)`. -/
theorem getElem_arRollout_succ_self (h : ARFunction D n) (x : Fin n → D) (t : ℕ) :
    (arRollout h x (t + 1))[t]'(by rw [length_arRollout]; omega) = h (x, arRollout h x t) := by
  simp only [arRollout_succ]
  rw [List.getElem_append_right (by rw [length_arRollout])]
  simp only [length_arRollout, Nat.sub_self, List.getElem_singleton]

/-- The token emitted at 1-indexed step `t` (`h^(t)(x)` for `t ≥ 1`; `main.tex:789`). For `t = 1`,
`arOutput h 1 x = h (x, [])`; for `t ≥ 1`, `arOutput h t x = h (x, arRollout h x (t - 1))`. -/
def arOutput (h : ARFunction D n) (t : ℕ) (x : Fin n → D) : D :=
  h (x, arRollout h x (t - 1))

/-- At step `1`, `arOutput h 1 x = h (x, [])`. -/
theorem arOutput_one (h : ARFunction D n) (x : Fin n → D) :
    arOutput h 1 x = h (x, []) := by
  rfl

@[simp]
theorem arOutput_succ (h : ARFunction D n) (t : ℕ) (x : Fin n → D) :
    arOutput h (t + 1) x = h (x, arRollout h x t) := by
  rfl

/-- Evaluation of `arOutput h t x` in terms of `arRollout h x (t - 1)`. -/
theorem arOutput_eq (h : ARFunction D n) (t : ℕ) (x : Fin n → D) :
    arOutput h t x = h (x, arRollout h x (t - 1)) := by
  rfl

/-- The `T`-step generated token trace `(h^(1)(x), …, h^(T)(x)) : Fin T → D`. -/
def arTrace (h : ARFunction D n) (T : ℕ) (x : Fin n → D) : Fin T → D :=
  fun t ↦ arOutput h (t.val + 1) x

/-- Coordinate evaluation of `arTrace`. -/
theorem arTrace_apply (h : ARFunction D n) (T : ℕ) (x : Fin n → D) (t : Fin T) :
    arTrace h T x t = h (x, arRollout h x t.val) := by
  rfl

/-- The `t`-step rollout list equals `List.ofFn (arTrace h t x)`. -/
theorem arRollout_eq_ofFn_arTrace (h : ARFunction D n) (x : Fin n → D) (t : ℕ) :
    arRollout h x t = List.ofFn (arTrace h t x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [arRollout_succ, List.ofFn_succ', List.concat_eq_append]
    exact congrArg (· ++ [h (x, arRollout h x t)]) ih

/-- The length-`t` prefix of `arTrace h T x` is `arRollout h x t.val`. -/
theorem prefixList_arTrace (h : ARFunction D n) (T : ℕ) (x : Fin n → D) (t : Fin T) :
    prefixList (arTrace h T x) t = arRollout h x t.val := by
  rw [arRollout_eq_ofFn_arTrace]
  rfl

/-- Two AR functions whose restrictions agree up to length `t - 1` produce identical `t`-step
rollouts. -/
theorem arRollout_congr {h₁ h₂ : ARFunction D n} {x : Fin n → D} {t : ℕ}
    (h : ∀ k < t, arRestrict h₁ k = arRestrict h₂ k) :
    arRollout h₁ x t = arRollout h₂ x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev := ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    rw [arRollout_succ, arRollout_succ, hprev]
    have hlen : (arRollout h₂ x t).length = t := length_arRollout h₂ x t
    have hstep := congrFun (h t (Nat.lt_succ_self t)) (x, fun i : Fin t ↦
      (arRollout h₂ x t)[i.val]'(by omega))
    rw [arRestrict_apply, arRestrict_apply] at hstep
    have hofFn : List.ofFn (fun i : Fin t ↦ (arRollout h₂ x t)[i.val]'(by omega)) =
        arRollout h₂ x t := by
      refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp
    rw [hofFn] at hstep
    rw [hstep]

/-- Two AR functions agreeing at every prefix length `< T` produce the same `T`-step output. -/
theorem arOutput_congr {h₁ h₂ : ARFunction D n} {T : ℕ} (hT : 1 ≤ T)
    (h : ∀ t : Fin T, arRestrict h₁ t.val = arRestrict h₂ t.val) (x : Fin n → D) :
    arOutput h₁ T x = arOutput h₂ T x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hT)
  rw [arOutput_succ, arOutput_succ]
  have hroll := arRollout_congr (h₁ := h₁) (h₂ := h₂) (x := x) (t := k)
    fun j hj ↦ h ⟨j, Nat.lt_succ_of_lt hj⟩
  rw [hroll]
  have hlen : (arRollout h₂ x k).length = k := length_arRollout h₂ x k
  have hlast := congrFun (h ⟨k, Nat.lt_succ_self k⟩)
    (x, fun i : Fin k ↦ (arRollout h₂ x k)[i.val]'(by omega))
  rw [arRestrict_apply, arRestrict_apply] at hlast
  have hofFn : List.ofFn (fun i : Fin k ↦ (arRollout h₂ x k)[i.val]'(by omega)) =
      arRollout h₂ x k := by
    refine List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp
  rw [hofFn] at hlast
  exact hlast

end Core

/-! ### AR Error, Realizability, and Learnability (Section 3.1, Definition 3.2) -/

section LearnabilityDefs

variable {D : Type*} [MeasurableSpace D] {n : ℕ}

/-- A sample of `m` context-and-continuation pairs `(x, z) ∈ D^n × D^T`. -/
abbrev ARSample (D : Type*) (n T m : ℕ) :=
  Fin m → (Fin n → D) × (Fin T → D)

/-- An AR learning algorithm mapping a sample of `m` sequences to an AR function. -/
abbrev ARLearner (D : Type*) (n T m : ℕ) :=
  ARSample D n T m → ARFunction D n

/-- The teacher-forcing sequence error of an AR hypothesis `h` over horizon `T` under a joint
distribution `μ` on `D^n × D^T`: `Pr_{(x,z) ~ μ}[∃ t < T, h(x, z_{<t}) ≠ z_t]`
(`main.tex:758`). -/
noncomputable def arError (T : ℕ) (μ : Measure ((Fin n → D) × (Fin T → D)))
    (h : ARFunction D n) : ℝ≥0∞ :=
  μ {p | ∃ t : Fin T, h (p.1, prefixList p.2 t) ≠ p.2 t}

/-- Measure-theoretic expansion of `arError`. -/
theorem arError_eq (T : ℕ) (μ : Measure ((Fin n → D) × (Fin T → D))) (h : ARFunction D n) :
    arError T μ h = μ {p | ∃ t : Fin T, h (p.1, prefixList p.2 t) ≠ p.2 t} := by
  rfl

/-- A distribution `μ` on `D^n × D^T` is *realizable* by an AR hypothesis `h` when
`arError T μ h = 0`, i.e. `h(x, z_{<t}) = z_t` for all `t < T` with probability `1`
(`main.tex:754`). -/
def IsARRealizableByFun (T : ℕ) (μ : Measure ((Fin n → D) × (Fin T → D)))
    (h : ARFunction D n) : Prop :=
  arError T μ h = 0

/-- Characterization of `IsARRealizableByFun`. -/
theorem isARRealizableByFun_iff {T : ℕ} {μ : Measure ((Fin n → D) × (Fin T → D))}
    {h : ARFunction D n} :
    IsARRealizableByFun T μ h ↔ arError T μ h = 0 := by
  rfl

/-- A distribution `μ` on `D^n × D^T` is *realizable* by an AR hypothesis class `H` when some
`h ∈ H` has zero teacher-forcing error under `μ` (`main.tex:754`). -/
def IsARRealizableBy (T : ℕ) (μ : Measure ((Fin n → D) × (Fin T → D)))
    (H : ARHypothesisClass D n) : Prop :=
  ∃ h ∈ H, IsARRealizableByFun T μ h

/-- Characterization of `IsARRealizableBy`. -/
theorem isARRealizableBy_iff {T : ℕ} {μ : Measure ((Fin n → D) × (Fin T → D))}
    {H : ARHypothesisClass D n} :
    IsARRealizableBy T μ H ↔ ∃ h ∈ H, IsARRealizableByFun T μ h := by
  rfl

/-- The set of all distributions on `D^n × D^T` realizable by `H`. -/
def arRealizableDistributions (T : ℕ) (H : ARHypothesisClass D n) :
    Set (Measure ((Fin n → D) × (Fin T → D))) :=
  {μ | IsARRealizableBy T μ H}

/-- Pushforward of an input distribution `μX` on `D^n` along the `T`-step rollout of `h`,
producing a sequence distribution on `D^n × D^T` realizable by `h`. -/
noncomputable def arRealizableMeasure (h : ARFunction D n) (T : ℕ)
    (μX : Measure (Fin n → D)) : Measure ((Fin n → D) × (Fin T → D)) :=
  μX.map (fun x ↦ (x, arTrace h T x))

/-- Expansion of `arRealizableMeasure` as a pushforward measure. -/
theorem arRealizableMeasure_eq (h : ARFunction D n) (T : ℕ) (μX : Measure (Fin n → D)) :
    arRealizableMeasure h T μX = μX.map (fun x ↦ (x, arTrace h T x)) := by
  rfl

/-- `IsARLearnerFor T m ε δ H` asserts that there exists an AR learner using `m` i.i.d. examples
that, for every probability distribution `μ` realizable by `H`, outputs with probability at least
`1 - δ` (i.e. failure probability `≤ δ`) a hypothesis `ĥ` with `arError T μ ĥ ≤ ε`
(Definition 3.2, `main.tex:756-759`). -/
def IsARLearnerFor (T m : ℕ) (ε δ : Set.Ioo (0 : ℝ≥0) 1)
    (H : ARHypothesisClass D n) : Prop :=
  ∃ A : ARLearner D n T m,
    ∀ (μ : Measure ((Fin n → D) × (Fin T → D))) [IsProbabilityMeasure μ],
      IsARRealizableBy T μ H →
      Measure.pi (fun _ : Fin m ↦ μ)
        {S : ARSample D n T m | (ε.val : ℝ≥0∞) < arError T μ (A S)} ≤ (δ.val : ℝ≥0∞)

/-- Characterization of `IsARLearnerFor`. -/
theorem isARLearnerFor_iff {T m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} {H : ARHypothesisClass D n} :
    IsARLearnerFor T m ε δ H ↔
      ∃ A : ARLearner D n T m,
        ∀ (μ : Measure ((Fin n → D) × (Fin T → D))) [IsProbabilityMeasure μ],
          IsARRealizableBy T μ H →
          Measure.pi (fun _ : Fin m ↦ μ)
            {S : ARSample D n T m | (ε.val : ℝ≥0∞) < arError T μ (A S)} ≤ (δ.val : ℝ≥0∞) := by
  rfl

/-- Proper AR learner predicate: additionally requires `A S ∈ H` for every sample `S`
(Definition 3.2, `main.tex:757`). -/
def IsProperARLearnerFor (T m : ℕ) (ε δ : Set.Ioo (0 : ℝ≥0) 1)
    (H : ARHypothesisClass D n) : Prop :=
  ∃ A : ARLearner D n T m,
    (∀ S, A S ∈ H) ∧
    ∀ (μ : Measure ((Fin n → D) × (Fin T → D))) [IsProbabilityMeasure μ],
      IsARRealizableBy T μ H →
      Measure.pi (fun _ : Fin m ↦ μ)
        {S : ARSample D n T m | (ε.val : ℝ≥0∞) < arError T μ (A S)} ≤ (δ.val : ℝ≥0∞)

/-- Characterization of `IsProperARLearnerFor`. -/
theorem isProperARLearnerFor_iff {T m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    {H : ARHypothesisClass D n} :
    IsProperARLearnerFor T m ε δ H ↔
      ∃ A : ARLearner D n T m,
        (∀ S, A S ∈ H) ∧
        ∀ (μ : Measure ((Fin n → D) × (Fin T → D))) [IsProbabilityMeasure μ],
          IsARRealizableBy T μ H →
          Measure.pi (fun _ : Fin m ↦ μ)
            {S : ARSample D n T m | (ε.val : ℝ≥0∞) < arError T μ (A S)} ≤ (δ.val : ℝ≥0∞) := by
  rfl

/-- Every proper AR learner is in particular an AR learner. -/
theorem IsProperARLearnerFor.toIsARLearnerFor {T m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    {H : ARHypothesisClass D n} (h : IsProperARLearnerFor T m ε δ H) :
    IsARLearnerFor T m ε δ H :=
  let ⟨A, _, hA⟩ := h
  ⟨A, hA⟩

/-- `H` is *AR Learnable* with sample complexity function `m : (0, 1)² → ℕ` (Definition 3.2,
`main.tex:756-759`). -/
def IsARLearnableWith (T : ℕ) (H : ARHypothesisClass D n)
    (m : Set.Ioo (0 : ℝ≥0) 1 → Set.Ioo (0 : ℝ≥0) 1 → ℕ) : Prop :=
  ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1, IsARLearnerFor T (m ε δ) ε δ H

/-- Characterization of `IsARLearnableWith`. -/
theorem isARLearnableWith_iff {T : ℕ} {H : ARHypothesisClass D n}
    {m : Set.Ioo (0 : ℝ≥0) 1 → Set.Ioo (0 : ℝ≥0) 1 → ℕ} :
    IsARLearnableWith T H m ↔
      ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1, IsARLearnerFor T (m ε δ) ε δ H := by
  rfl

/-- `H` is *properly AR Learnable* with sample complexity function `m : (0, 1)² → ℕ`. -/
def IsProperARLearnableWith (T : ℕ) (H : ARHypothesisClass D n)
    (m : Set.Ioo (0 : ℝ≥0) 1 → Set.Ioo (0 : ℝ≥0) 1 → ℕ) : Prop :=
  ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1, IsProperARLearnerFor T (m ε δ) ε δ H

/-- Characterization of `IsProperARLearnableWith`. -/
theorem isProperARLearnableWith_iff {T : ℕ} {H : ARHypothesisClass D n}
    {m : Set.Ioo (0 : ℝ≥0) 1 → Set.Ioo (0 : ℝ≥0) 1 → ℕ} :
    IsProperARLearnableWith T H m ↔
      ∀ ε δ : Set.Ioo (0 : ℝ≥0) 1, IsProperARLearnerFor T (m ε δ) ε δ H := by
  rfl

/-- `H` is *AR Learnable* over horizon `T` (Definition 3.2, `main.tex:756-759`). -/
def IsARLearnable (T : ℕ) (H : ARHypothesisClass D n) : Prop :=
  ∃ m, IsARLearnableWith T H m

/-- Characterization of `IsARLearnable`. -/
theorem isARLearnable_iff {T : ℕ} {H : ARHypothesisClass D n} :
    IsARLearnable T H ↔ ∃ m, IsARLearnableWith T H m := by
  rfl

/-- Proper realizable PAC learner for a concept class `C` (outputs `A S ∈ C`). -/
def IsProperPACLearnerFor {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : ℕ) (ε δ : Set.Ioo (0 : ℝ≥0) 1) (C : ConceptClass α β) : Prop :=
  ∃ A : Learner α β m,
    (∀ S, A S ∈ C) ∧
    ∀ (μ : Measure (α × β)) [IsProbabilityMeasure μ],
      IsRealizableBy μ C →
      Measure.pi (fun _ : Fin m ↦ μ)
        {S : LabeledSample α β m | (ε.val : ℝ≥0∞) < error μ (A S)} ≤ (δ.val : ℝ≥0∞)

/-- Characterization of `IsProperPACLearnerFor`. -/
theorem isProperPACLearnerFor_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1} {C : ConceptClass α β} :
    IsProperPACLearnerFor m ε δ C ↔
      ∃ A : Learner α β m,
        (∀ S, A S ∈ C) ∧
        ∀ (μ : Measure (α × β)) [IsProbabilityMeasure μ],
          IsRealizableBy μ C →
          Measure.pi (fun _ : Fin m ↦ μ)
            {S : LabeledSample α β m | (ε.val : ℝ≥0∞) < error μ (A S)} ≤ (δ.val : ℝ≥0∞) := by
  rfl

/-- Every proper realizable PAC learner is a `Cslib` realizable PAC learner. -/
theorem IsProperPACLearnerFor.toIsPACLearnerFor {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {m : ℕ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    {C : ConceptClass α β} (h : IsProperPACLearnerFor m ε δ C) :
    IsPACLearnerFor m ε δ C (realizableDistributions C) := by
  obtain ⟨A, _, hA⟩ := h
  refine ⟨A, fun μ _ hμ ↦ ?_⟩
  simpa only [IsRealizableBy.optimalError_eq_zero hμ, zero_add] using hA μ hμ

end LearnabilityDefs

/-! ### Target Computation, Approximation, and Length Complexity (Sections 3.2–3.3) -/

section ApproxAndLength

variable {D : Type*} {n : ℕ}

/-- An AR hypothesis `h` *computes* `f : (Fin n → D) → D` in `T` steps if `h^(T)(x) = f(x)` for
every input `x` (Definition 3.5 / `def:target_approx`, `main.tex:792-795`). -/
def ARComputes (h : ARFunction D n) (T : ℕ) (f : (Fin n → D) → D) : Prop :=
  ∀ x : Fin n → D, arOutput h T x = f x

/-- Characterization of `ARComputes`. -/
theorem arComputes_iff {h : ARFunction D n} {T : ℕ} {f : (Fin n → D) → D} :
    ARComputes h T f ↔ ∀ x : Fin n → D, arOutput h T x = f x := by
  rfl

/-- An AR hypothesis `h` *`ε`-approximates* `f` in `T` steps w.r.t. a distribution `μX` over
`D^n` if `Pr_{μX}[h^(T)(x) ≠ f(x)] ≤ ε` (Definition 3.5 / `def:target_approx`,
`main.tex:792-795`). -/
def AREpsApproximates [MeasurableSpace D] (μX : Measure (Fin n → D)) (ε : ℝ≥0∞)
    (h : ARFunction D n) (T : ℕ) (f : (Fin n → D) → D) : Prop :=
  μX {x : Fin n → D | arOutput h T x ≠ f x} ≤ ε

/-- Characterization of `AREpsApproximates`. -/
theorem arEpsApproximates_iff [MeasurableSpace D] {μX : Measure (Fin n → D)} {ε : ℝ≥0∞}
    {h : ARFunction D n} {T : ℕ} {f : (Fin n → D) → D} :
    AREpsApproximates μX ε h T f ↔ μX {x : Fin n → D | arOutput h T x ≠ f x} ≤ ε := by
  rfl

/-- `H` computes concept class `F` in `T` steps (`T ≥ 1`): every `f ∈ F` is computed by some
`h ∈ H` after `T` steps (`main.tex:846-848`). -/
def ComputesInSteps (H : ARHypothesisClass D n) (F : ConceptClass (Fin n → D) D)
    (T : ℕ) : Prop :=
  1 ≤ T ∧ ∀ f ∈ F, ∃ h ∈ H, ARComputes h T f

/-- Characterization of `ComputesInSteps`. -/
theorem computesInSteps_iff {H : ARHypothesisClass D n} {F : ConceptClass (Fin n → D) D} {T : ℕ} :
    ComputesInSteps H F T ↔ 1 ≤ T ∧ ∀ f ∈ F, ∃ h ∈ H, ARComputes h T f := by
  rfl

/-- `H` computes `F` with *length complexity* `T` if `T` is the minimal positive integer such
that `H` computes `F` in `T` steps (Definition 3.10, `main.tex:846-848`). -/
def HasLengthComplexity (H : ARHypothesisClass D n) (F : ConceptClass (Fin n → D) D)
    (T : ℕ) : Prop :=
  ComputesInSteps H F T ∧ ∀ T', ComputesInSteps H F T' → T ≤ T'

/-- Characterization of `HasLengthComplexity`. -/
theorem hasLengthComplexity_iff {H : ARHypothesisClass D n} {F : ConceptClass (Fin n → D) D}
    {T : ℕ} :
    HasLengthComplexity H F T ↔
      ComputesInSteps H F T ∧ ∀ T', ComputesInSteps H F T' → T ≤ T' := by
  rfl

/-- Length complexity is unique whenever it exists. -/
theorem HasLengthComplexity.unique {H : ARHypothesisClass D n}
    {F : ConceptClass (Fin n → D) D} {T₁ T₂ : ℕ}
    (h₁ : HasLengthComplexity H F T₁) (h₂ : HasLengthComplexity H F T₂) : T₁ = T₂ :=
  le_antisymm (h₁.2 T₂ h₂.1) (h₂.2 T₁ h₁.1)

/-- Any upper bound `ComputesInSteps H F T` yields an exact length complexity `T₀ ≤ T`. -/
theorem exists_hasLengthComplexity_of_computesInSteps {H : ARHypothesisClass D n}
    {F : ConceptClass (Fin n → D) D} {T : ℕ} (h : ComputesInSteps H F T) :
    ∃ T₀ ≤ T, HasLengthComplexity H F T₀ := by
  classical
  refine ⟨Nat.find ⟨T, h⟩, Nat.find_min' ⟨T, h⟩ h, Nat.find_spec ⟨T, h⟩,
    fun T' hT' ↦ Nat.find_min' ⟨T, h⟩ hT'⟩

/-- `H` `ε`-approximates concept class `F` w.r.t. `μX` in `T` steps (`T ≥ 1`; Definition 3.10,
`main.tex:847-848`). -/
def ApproxInSteps [MeasurableSpace D] (μX : Measure (Fin n → D)) (ε : ℝ≥0∞)
    (H : ARHypothesisClass D n) (F : ConceptClass (Fin n → D) D) (T : ℕ) : Prop :=
  1 ≤ T ∧ ∀ f ∈ F, ∃ h ∈ H, AREpsApproximates μX ε h T f

/-- Characterization of `ApproxInSteps`. -/
theorem approxInSteps_iff [MeasurableSpace D] {μX : Measure (Fin n → D)} {ε : ℝ≥0∞}
    {H : ARHypothesisClass D n} {F : ConceptClass (Fin n → D) D} {T : ℕ} :
    ApproxInSteps μX ε H F T ↔ 1 ≤ T ∧ ∀ f ∈ F, ∃ h ∈ H, AREpsApproximates μX ε h T f := by
  rfl

/-- `H` `ε`-approximates `F` w.r.t. `μX` with *length complexity* `T` (minimal such `T ≥ 1`;
Definition 3.10, `main.tex:847-848`). -/
def HasApproxLengthComplexity [MeasurableSpace D] (μX : Measure (Fin n → D)) (ε : ℝ≥0∞)
    (H : ARHypothesisClass D n) (F : ConceptClass (Fin n → D) D) (T : ℕ) : Prop :=
  ApproxInSteps μX ε H F T ∧ ∀ T', ApproxInSteps μX ε H F T' → T ≤ T'

/-- Characterization of `HasApproxLengthComplexity`. -/
theorem hasApproxLengthComplexity_iff [MeasurableSpace D] {μX : Measure (Fin n → D)} {ε : ℝ≥0∞}
    {H : ARHypothesisClass D n} {F : ConceptClass (Fin n → D) D} {T : ℕ} :
    HasApproxLengthComplexity μX ε H F T ↔
      ApproxInSteps μX ε H F T ∧ ∀ T', ApproxInSteps μX ε H F T' → T ≤ T' := by
  rfl

end ApproxAndLength

/-! ### Linear Next-Token Predictors (`H^Lin_t` and `H^Lin`, Definition 3.4) -/

section LinearPredictors

variable {D : Type*} [Fintype D] [Nonempty D] [LinearOrder D]

/-- Deterministic `arg max_{a ∈ D} score a`, breaking ties in favor of the largest token under
`LinearOrder D`. For `D = Bool` (`false < true`), ties break to `true`, matching the threshold
convention `1_{x ≥ 0}`. -/
noncomputable def argmaxToken (score : D → ℝ) : D := by
  classical
  have hne : (Finset.univ.filter fun a : D ↦ ∀ b : D, score b ≤ score a).Nonempty := by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun b ↦ ha b (Finset.mem_univ b)⟩⟩
  exact (Finset.univ.filter fun a : D ↦ ∀ b : D, score b ≤ score a).max' hne

/-- `argmaxToken score` attains the global maximum of `score` over `D`. -/
theorem score_le_argmaxToken (score : D → ℝ) (d : D) :
    score d ≤ score (argmaxToken score) := by
  classical
  have hmem := Finset.max'_mem
    (Finset.univ.filter fun a : D ↦ ∀ b : D, score b ≤ score a)
    (by
      obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun b ↦ ha b (Finset.mem_univ b)⟩⟩)
  exact (Finset.mem_filter.mp hmem).2 d

/-- Every maximizer of `score` is `≤ argmaxToken score` under `LinearOrder D`. -/
theorem le_argmaxToken_of_score_eq (score : D → ℝ) {d : D}
    (hd : score d = score (argmaxToken score)) : d ≤ argmaxToken score := by
  classical
  refine Finset.le_max' (Finset.univ.filter fun a : D ↦ ∀ b : D, score b ≤ score a) d ?_
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ d, fun b ↦ ?_⟩
  rw [hd]
  exact score_le_argmaxToken score b

/-- A strict unique maximizer `d₀` equals `argmaxToken score`. -/
theorem argmaxToken_eq_of_strict_max (score : D → ℝ) {d₀ : D}
    (hstrict : ∀ d : D, d ≠ d₀ → score d < score d₀) : argmaxToken score = d₀ := by
  by_contra hne
  exact (hstrict (argmaxToken score) hne).not_ge (score_le_argmaxToken score d₀)

/-- If `a < b` and `argmaxToken score = a`, then `score b < score a` strictly. -/
theorem score_lt_of_argmaxToken_eq_of_lt (score : D → ℝ) {a b : D}
    (hab : a < b) (ha : argmaxToken score = a) : score b < score a := by
  have hle : score b ≤ score a := ha ▸ score_le_argmaxToken score b
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hba : b ≤ a := ha ▸ le_argmaxToken_of_score_eq score (ha.symm ▸ heq)
  exact hab.not_ge hba

/-- On `Bool`, `argmaxToken score = true` iff `score false ≤ score true`. -/
theorem argmaxToken_bool_eq_true_iff (score : Bool → ℝ) :
    argmaxToken score = true ↔ score false ≤ score true := by
  constructor
  · intro h
    simpa [h] using score_le_argmaxToken score false
  · intro hle
    cases h : argmaxToken score
    · have hge : score true ≤ score false := by
        simpa [h] using score_le_argmaxToken score true
      have heq : score true = score (argmaxToken score) := by
        rw [h]; linarith
      have htf : true ≤ false := by
        simpa [h] using le_argmaxToken_of_score_eq score heq
      exact absurd htf (by decide)
    · rfl

/-- On `Bool`, `argmaxToken score` agrees with `decide (score false ≤ score true)`. -/
theorem argmaxToken_bool_eq_decide (score : Bool → ℝ) :
    argmaxToken score = decide (score false ≤ score true) := by
  rw [Bool.eq_iff_iff, argmaxToken_bool_eq_true_iff, decide_eq_true_iff]

end LinearPredictors

section LinearScore

variable {D : Type*}

/-- The linear score `⟨W_a, ψ([x, z])⟩` for a candidate token `a ∈ D`, given token embedding
`ψ : D → (Fin d → ℝ)` and weight tensor `W : D → Fin d → Fin (n + t) → ℝ`
(Definition 3.4, `main.tex:778-780`). -/
def linearScore {d n t : ℕ} (ψ : D → Fin d → ℝ) (W : D → Fin d → Fin (n + t) → ℝ)
    (a : D) (x : Fin n → D) (z : Fin t → D) : ℝ :=
  ∑ j : Fin d, ∑ i : Fin (n + t), W a j i * ψ (Fin.append x z i) j

/-- Explicit double-sum formula for `linearScore`. -/
theorem linearScore_eq {d n t : ℕ} (ψ : D → Fin d → ℝ) (W : D → Fin d → Fin (n + t) → ℝ)
    (a : D) (x : Fin n → D) (z : Fin t → D) :
    linearScore ψ W a x z =
      ∑ j : Fin d, ∑ i : Fin (n + t), W a j i * ψ (Fin.append x z i) j := by
  rfl

/-- `linearScore` is additive in the weight tensor `W`. -/
theorem linearScore_add {d n t : ℕ} (ψ : D → Fin d → ℝ)
    (W₁ W₂ : D → Fin d → Fin (n + t) → ℝ) (a : D) (x : Fin n → D) (z : Fin t → D) :
    linearScore ψ (W₁ + W₂) a x z =
      linearScore ψ W₁ a x z + linearScore ψ W₂ a x z := by
  simp [linearScore, add_mul, Finset.sum_add_distrib]

/-- `linearScore` is homogeneous in the weight tensor `W`. -/
theorem linearScore_smul {d n t : ℕ} (ψ : D → Fin d → ℝ) (r : ℝ)
    (W : D → Fin d → Fin (n + t) → ℝ) (a : D) (x : Fin n → D) (z : Fin t → D) :
    linearScore ψ (r • W) a x z = r * linearScore ψ W a x z := by
  simp [linearScore, mul_assoc, ← Finset.mul_sum]

end LinearScore

section LinearClass

variable {D : Type*} [Fintype D] [Nonempty D] [LinearOrder D]

/-- The linear next-token predictor `h_W(x, z) = arg max_{a ∈ D} ⟨W_a, ψ([x, z])⟩`
(Definition 3.4, `main.tex:778-780`). -/
noncomputable def linearPredictor {d n t : ℕ} (ψ : D → Fin d → ℝ)
    (W : D → Fin d → Fin (n + t) → ℝ) : (Fin n → D) × (Fin t → D) → D :=
  fun p ↦ argmaxToken fun a ↦ linearScore ψ W a p.1 p.2

/-- Evaluation of `linearPredictor` as `argmaxToken` of `linearScore`. -/
theorem linearPredictor_apply {d n t : ℕ} (ψ : D → Fin d → ℝ)
    (W : D → Fin d → Fin (n + t) → ℝ) (p : (Fin n → D) × (Fin t → D)) :
    linearPredictor ψ W p = argmaxToken fun a ↦ linearScore ψ W a p.1 p.2 := by
  rfl

/-- The class `H^Lin_t` of linear next-token predictors on `(x, z) ∈ D^n × D^t`
(Definition 3.4, `main.tex:778-780`). -/
noncomputable def LinearPredictorClass {d : ℕ} (ψ : D → Fin d → ℝ) (n t : ℕ) :
    ConceptClass ((Fin n → D) × (Fin t → D)) D :=
  Set.range (linearPredictor (n := n) (t := t) ψ)

/-- Membership characterization for `LinearPredictorClass`. -/
theorem mem_linearPredictorClass {d n t : ℕ} {ψ : D → Fin d → ℝ}
    {f : (Fin n → D) × (Fin t → D) → D} :
    f ∈ LinearPredictorClass ψ n t ↔
      ∃ W : D → Fin d → Fin (n + t) → ℝ, linearPredictor ψ W = f := by
  rfl

/-- The infinite-horizon linear AR hypothesis class `H^Lin = H^Lin_0 × H^Lin_1 × ⋯`
(`main.tex:781`). -/
noncomputable def LinearARClass {d : ℕ} (ψ : D → Fin d → ℝ) (n : ℕ) : ARHypothesisClass D n :=
  arInfProductClass (fun t ↦ LinearPredictorClass ψ n t)

/-- `LinearARClass ψ n` equals the infinite product of `LinearPredictorClass ψ n t`. -/
theorem linearARClass_eq_arInfProductClass {d : ℕ} (ψ : D → Fin d → ℝ) (n : ℕ) :
    LinearARClass ψ n = arInfProductClass (fun t ↦ LinearPredictorClass ψ n t) := by
  rfl

/-- Membership characterization for `LinearARClass`. -/
theorem mem_linearARClass {d n : ℕ} {ψ : D → Fin d → ℝ} {h : ARFunction D n} :
    h ∈ LinearARClass ψ n ↔ ∀ t : ℕ, arRestrict h t ∈ LinearPredictorClass ψ n t := by
  rfl

end LinearClass

/-- The canonical one-hot embedding `Bool → (Fin 2 → ℝ)` sending `false ↦ ![1, 0]` and
`true ↦ ![0, 1]`. -/
def oneHotEmbedding : Bool → Fin 2 → ℝ
  | false => ![1, 0]
  | true => ![0, 1]

@[simp]
theorem oneHotEmbedding_false_zero : oneHotEmbedding false 0 = 1 := by
  rfl

@[simp]
theorem oneHotEmbedding_false_one : oneHotEmbedding false 1 = 0 := by
  rfl

@[simp]
theorem oneHotEmbedding_true_zero : oneHotEmbedding true 0 = 0 := by
  rfl

@[simp]
theorem oneHotEmbedding_true_one : oneHotEmbedding true 1 = 1 := by
  rfl

/-! ### Parity Classes (`P_n`, `P_{m,k}`, and `H^(k)`, Section 3.3) -/

section ParityClasses

/-- The class `P_n = {χ_A : A ⊆ [n]}` of all parity functions on `n` bits (`main.tex:861`). -/
def ParityClass (n : ℕ) : ConceptClass (Fin n → Bool) Bool :=
  Set.range fun A : Finset (Fin n) ↦ Cslib.parityOn A

/-- Membership characterization for `ParityClass`. -/
theorem mem_parityClass {n : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ ParityClass n ↔ ∃ A : Finset (Fin n), Cslib.parityOn A = f := by
  rfl

/-- The class `P_{m,k} = {χ_A : A ⊆ [m], |A| ≤ k}` of parities of degree at most `k` on
`m = n + t` bits, viewed on `(Fin n → Bool) × (Fin t → Bool)` (`main.tex:873`). -/
def BoundedParityClass (n t k : ℕ) : ConceptClass ((Fin n → Bool) × (Fin t → Bool)) Bool :=
  {f | ∃ S : Finset (Fin (n + t)), S.card ≤ k ∧
    ∀ p : (Fin n → Bool) × (Fin t → Bool), f p = Cslib.parityOn S (Fin.append p.1 p.2)}

/-- Membership characterization for `BoundedParityClass`. -/
theorem mem_boundedParityClass {n t k : ℕ} {f : (Fin n → Bool) × (Fin t → Bool) → Bool} :
    f ∈ BoundedParityClass n t k ↔
      ∃ S : Finset (Fin (n + t)), S.card ≤ k ∧
        ∀ p, f p = Cslib.parityOn S (Fin.append p.1 p.2) := by
  rfl

/-- The AR hypothesis class `H^(k) = P_{n,k} × P_{n+1,k} × ⋯` of bounded-degree parity
next-token predictors (`main.tex:875`). -/
def BoundedParityARClass (n k : ℕ) : ARHypothesisClass Bool n :=
  arInfProductClass (fun t ↦ BoundedParityClass n t k)

/-- Membership characterization for `BoundedParityARClass`. -/
theorem mem_boundedParityARClass {n k : ℕ} {h : ARFunction Bool n} :
    h ∈ BoundedParityARClass n k ↔
      ∀ t : ℕ, arRestrict h t ∈ BoundedParityClass n t k := by
  rfl

end ParityClasses

end Papers.arxiv_2309_06979
