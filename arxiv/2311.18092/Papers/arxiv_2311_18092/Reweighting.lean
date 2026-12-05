module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Fully lifted
   interpolating comparisons of bilinearly indexed random processes", arXiv:2311.18092,
   https://arxiv.org/abs/2311.18092. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2311_18092.CascadeBounds

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Nested Reweighting Operators, Tail-Exponential Envelopes, and Fubini Collapse

Calculus for the nested reweighting operators `phiOp` ($\Phi_{\mathcal{U}_k}$), their decreasing
products `phiChain`, and the unnormalized moment operators `rawOp` and `rawChain` from
`arXiv:2311.18092v1` (`nflgscompxy.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_18092.IsLevelInvariant`, `Papers.arxiv_2311_18092.HasTailExpBound`:
  invariance below level `k` and joint continuity with linear-exponential `tailL1Norm k` bounds.
- `Papers.arxiv_2311_18092.rawOp`, `Papers.arxiv_2311_18092.rawChain`,
  `Papers.arxiv_2311_18092.rawChain_succ`, `Papers.arxiv_2311_18092.rawChain_succ_of_le`,
  `Papers.arxiv_2311_18092.phiChain_succ_of_le`,
  `Papers.arxiv_2311_18092.rawOp_div_zetaCascade`,
  `Papers.arxiv_2311_18092.rawChain_div_zetaCascade`: unnormalized moment operators and bridges.
- `Papers.arxiv_2311_18092.allLevelsMeasure`, `Papers.arxiv_2311_18092.fullGaussianMeasure`,
  `Papers.arxiv_2311_18092.cascadeWeightFrom`,
  `Papers.arxiv_2311_18092.cascadeWeightFrom_of_ge`,
  `Papers.arxiv_2311_18092.cascadeWeight`,
  `Papers.arxiv_2311_18092.expectOuter_phiChain_eq_integral_full`,
  `Papers.arxiv_2311_18092.expectOuter_phiChain_zero_eq_integral_full`,
  `Papers.arxiv_2311_18092.expectOuter_rawChain_div_eq_integral_full`: joint product Gaussian law
  and Fubini collapse of nested expectations.

## Source correspondence

- `arXiv:2311.18092v1` (`nflgscompxy.tex`): `\label{eq:rthlev2genanal9}`–
  `\label{eq:rthlev2genanal14}`, `\label{eq:genAanal19e}`–`\label{eq:genAanal19f}`,
  `\label{eq:lev2genAanal19d2}`–`\label{eq:lev2genAanal19f}`, `\label{eq:rthlev2genanal24}`–
  `\label{eq:rthlev2genanal26}`, `\label{eq:thm3eq4}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_18092

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

local instance instFirstCountableMatrixReweight {m n : ℕ} :
    FirstCountableTopology (Matrix (Fin m) (Fin n) ℝ) :=
  inferInstanceAs (FirstCountableTopology (Fin m → Fin n → ℝ))

local notation "Mat" m:max n:max => Matrix (Fin m) (Fin n) ℝ
local notation "Lev" m:max n:max r:max => Fin (r + 1) → LevelSample m n
local notation "CFn" m:max n:max r:max =>
  Matrix (Fin m) (Fin n) ℝ → (Fin (r + 1) → LevelSample m n) → ℝ

section ChainCombinators
variable {r : ℕ} {α : Type*} {op : (k : ℕ) → k < r → α → α} {ch : ℕ → (b : ℕ) → b ≤ r → α → α}

private lemma ch_self (h0 : ∀ a hb F, ch a 0 hb F = F)
    (hs : ∀ a b (hb : b + 1 ≤ r) F,
      ch a (b + 1) hb F = if a ≤ b then op b hb (ch a b (Nat.le_of_succ_le hb) F) else F)
    (b : ℕ) (hb : b ≤ r) (F : α) : ch b b hb F = F := by
  cases b with | zero => exact h0 0 hb F | succ b => rw [hs]; simp

private lemma ch_split (h0 : ∀ a hb F, ch a 0 hb F = F)
    (hs : ∀ a b (hb : b + 1 ≤ r) F,
      ch a (b + 1) hb F = if a ≤ b then op b hb (ch a b (Nat.le_of_succ_le hb) F) else F)
    {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ r) (F : α) :
    ch c b hb (ch a c (hcb.trans hb) F) = ch a b hb F := by
  induction b with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hcb; obtain rfl := Nat.eq_zero_of_le_zero hac; rw [h0, h0]
  | succ b ih =>
    rcases eq_or_lt_of_le hcb with rfl | hlt
    · exact ch_self h0 hs _ hb _
    · have hcb' := Nat.le_of_lt_succ hlt
      rw [hs, hs]; simp only [hcb', hac.trans hcb', ↓reduceIte, ih hcb']

private lemma ch_upgrade (P : ℕ → α → Prop) (h0 : ∀ a hb F, ch a 0 hb F = F)
    (hs : ∀ a b (hb : b + 1 ≤ r) F,
      ch a (b + 1) hb F = if a ≤ b then op b hb (ch a b (Nat.le_of_succ_le hb) F) else F)
    (hop : ∀ k (hk : k < r) F, P k F → P (k + 1) (op k hk F))
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ r) {F : α} (hF : P a F) : P b (ch a b hb F) := by
  induction b with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hab; simpa only [h0] using hF
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simpa only [ch_self h0 hs _ hb] using hF
    · have hab' := Nat.le_of_lt_succ hlt
      rw [hs]; simp only [hab', ↓reduceIte]; exact hop b hb _ (ih hab' (Nat.le_of_succ_le hb))

private lemma ch_pres (Q : α → Prop) (h0 : ∀ a hb F, ch a 0 hb F = F)
    (hs : ∀ a b (hb : b + 1 ≤ r) F,
      ch a (b + 1) hb F = if a ≤ b then op b hb (ch a b (Nat.le_of_succ_le hb) F) else F)
    (hop : ∀ k (hk : k < r) F, Q F → Q (op k hk F))
    (a b : ℕ) (hb : b ≤ r) {F : α} (hF : Q F) : Q (ch a b hb F) := by
  induction b with
  | zero => simpa only [h0] using hF
  | succ b ih => rw [hs]; split_ifs <;> [exact hop b hb _ (ih (Nat.le_of_succ_le hb)); exact hF]
end ChainCombinators

/-! ### 1. Level invariance below cascade index `k` -/

/-- Functional `F G U` is invariant under updates to coordinates `idx` with `idx.1 < k`. -/
def IsLevelInvariant {m n r : ℕ} (k : ℕ) (F : CFn m n r) : Prop :=
  ∀ (idx : Fin (r + 1)), idx.1 < k → ∀ G U uk, F G (Function.update U idx uk) = F G U

lemma isLevelInvariant_def {m n r : ℕ} (k : ℕ) (F : CFn m n r) :
    IsLevelInvariant k F ↔
      ∀ (idx : Fin (r + 1)), idx.1 < k → ∀ G U uk, F G (Function.update U idx uk) = F G U := Iff.rfl
@[simp] lemma isLevelInvariant_zero {m n r : ℕ} (F : CFn m n r) : IsLevelInvariant 0 F :=
  fun _ h ↦ absurd h (Nat.not_lt_zero _)

section LevelInvariantAlgebra
variable {m n r k k₁ k₂ : ℕ} {F F₁ F₂ : CFn m n r}

lemma IsLevelInvariant.mono (hk : k₁ ≤ k₂) (hF : IsLevelInvariant k₂ F) : IsLevelInvariant k₁ F :=
  fun idx hidx ↦ hF idx (hidx.trans_le hk)
lemma IsLevelInvariant.const (k : ℕ) (c : ℝ) :
    IsLevelInvariant k (fun (_ : Mat m n) (_ : Lev m n r) ↦ c) := fun _ _ _ _ _ ↦ rfl
lemma IsLevelInvariant.add (h₁ : IsLevelInvariant k F₁) (h₂ : IsLevelInvariant k F₂) :
    IsLevelInvariant k (fun G U ↦ F₁ G U + F₂ G U) :=
  fun i hi G U u ↦ congrArg₂ (· + ·) (h₁ i hi G U u) (h₂ i hi G U u)
lemma IsLevelInvariant.sub (h₁ : IsLevelInvariant k F₁) (h₂ : IsLevelInvariant k F₂) :
    IsLevelInvariant k (fun G U ↦ F₁ G U - F₂ G U) :=
  fun i hi G U u ↦ congrArg₂ (· - ·) (h₁ i hi G U u) (h₂ i hi G U u)
lemma IsLevelInvariant.neg (h : IsLevelInvariant k F) : IsLevelInvariant k (fun G U ↦ -F G U) :=
  fun i hi G U u ↦ congrArg Neg.neg (h i hi G U u)
lemma IsLevelInvariant.mul (h₁ : IsLevelInvariant k F₁) (h₂ : IsLevelInvariant k F₂) :
    IsLevelInvariant k (fun G U ↦ F₁ G U * F₂ G U) :=
  fun i hi G U u ↦ congrArg₂ (· * ·) (h₁ i hi G U u) (h₂ i hi G U u)
lemma IsLevelInvariant.div (h₁ : IsLevelInvariant k F₁) (h₂ : IsLevelInvariant k F₂) :
    IsLevelInvariant k (fun G U ↦ F₁ G U / F₂ G U) :=
  fun i hi G U u ↦ congrArg₂ (· / ·) (h₁ i hi G U u) (h₂ i hi G U u)
lemma IsLevelInvariant.const_mul (c : ℝ) (h : IsLevelInvariant k F) :
    IsLevelInvariant k (fun G U ↦ c * F G U) := (IsLevelInvariant.const k c).mul h
lemma IsLevelInvariant.rpow_const (α : ℝ) (h : IsLevelInvariant k F) :
    IsLevelInvariant k (fun G U ↦ (F G U) ^ α) :=
  fun i hi G U u ↦ congrArg (· ^ α) (h i hi G U u)
lemma IsLevelInvariant.finset_sum {ι : Type*} (s : Finset ι) {F : ι → CFn m n r}
    (h : ∀ i ∈ s, IsLevelInvariant k (F i)) : IsLevelInvariant k (fun G U ↦ ∑ i ∈ s, F i G U) :=
  fun idx hidx G U uk ↦ Finset.sum_congr rfl fun i hi ↦ h i hi idx hidx G U uk
lemma IsLevelInvariant.finset_prod {ι : Type*} (s : Finset ι) {F : ι → CFn m n r}
    (h : ∀ i ∈ s, IsLevelInvariant k (F i)) : IsLevelInvariant k (fun G U ↦ ∏ i ∈ s, F i G U) :=
  fun idx hidx G U uk ↦ Finset.prod_congr rfl fun i hi ↦ h i hi idx hidx G U uk

/-- An `r`-level-invariant functional depends on `U` solely through `U (Fin.last r)`. -/
theorem IsLevelInvariant.eq_update_last (hF : IsLevelInvariant r F) (G U) :
    F G U = F G (Function.update 0 (Fin.last r) (U (Fin.last r))) := by
  suffices ∀ k ≤ r, ∀ V, (∀ i : Fin (r + 1), k ≤ i.1 → V i = U i) → F G U = F G V from
    this r le_rfl _ fun i hi ↦ by
      obtain rfl : i = Fin.last r := Fin.ext (by rw [Fin.val_last]; omega); simp
  intro k; induction k with
  | zero => intro _ V hV; congr 1; exact funext fun i ↦ (hV i (Nat.zero_le _)).symm
  | succ k ih =>
    intro hk V hV; let ik : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    rw [← hF ik hk G V (U ik)]; refine ih (Nat.le_of_succ_le hk) _ fun i hi ↦ ?_
    by_cases hEq : i = ik; · subst hEq; exact Function.update_self _ _ _
    · rw [Function.update_of_ne hEq]
      exact hV i (by have : i.1 ≠ k := Fin.val_ne_of_ne hEq; omega)
end LevelInvariantAlgebra

section LevelInvariantCascade
variable {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
  (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)

local notation "ζC" => zetaCascade x y p q mVec β s t
local notation "ΦOp" => Papers.arxiv_2311_18092.phiOp x y p q mVec β s t
local notation "ΦCh" => Papers.arxiv_2311_18092.phiChain x y p q mVec β s t

lemma isLevelInvariant_zetaCascade {k : ℕ} (hk : k ≤ r) : IsLevelInvariant k (ζC k hk) :=
  fun _ hidx G U uk ↦ zetaCascade_update_of_lt x y p q mVec β s t hk hidx G U uk
lemma isLevelInvariant_phiOp {k : ℕ} (hk : k < r) {F} (hF : IsLevelInvariant k F) :
    IsLevelInvariant (k + 1) (ΦOp k hk F) := by
  intro idx hidx G U uk
  rw [phiOp_def, phiOp_def, zetaCascade_update_of_lt x y p q mVec β s t hk hidx G U uk]
  refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_); dsimp only
  by_cases hEq : idx = ⟨k, Nat.lt_succ_of_lt hk⟩; · rw [← hEq, Function.update_idem]
  · have hlt : idx.1 < k := by have : idx.1 ≠ k := Fin.val_ne_of_ne hEq; omega
    rw [Function.update_comm hEq,
      zetaCascade_update_of_lt x y p q mVec β s t hk.le hlt G _ uk, hF idx hlt G _ uk]
lemma isLevelInvariant_phiChain {a b : ℕ} (hab : a ≤ b) (hb : b ≤ r) {F}
    (hF : IsLevelInvariant a F) : IsLevelInvariant b (ΦCh a b hb F) :=
  ch_upgrade IsLevelInvariant (phiChain_zero x y p q mVec β s t) (phiChain_succ x y p q mVec β s t)
    (fun _ hk _ ↦ isLevelInvariant_phiOp x y p q mVec β s t hk) hab hb hF
lemma isLevelInvariant_phiChain_zero (b : ℕ) (hb : b ≤ r) (F) :
    IsLevelInvariant b (ΦCh 0 b hb F) :=
  isLevelInvariant_phiChain x y p q mVec β s t (Nat.zero_le b) hb (isLevelInvariant_zero F)
end LevelInvariantCascade

/-! ### 2. Tail-exponential envelope `HasTailExpBound` and Gaussian integrability -/

/-- Joint continuity in `(G, U)` with bound `|F G U| ≤ K * exp (B * tailL1Norm k G U)`. -/
def HasTailExpBound {m n r : ℕ} (k : ℕ) (F : CFn m n r) : Prop :=
  Continuous (fun ω : Mat m n × (Lev m n r) ↦ F ω.1 ω.2) ∧
    ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ ∀ G U, |F G U| ≤ K * Real.exp (B * tailL1Norm k G U)

lemma hasTailExpBound_def {m n r : ℕ} (k : ℕ) (F : CFn m n r) :
    HasTailExpBound k F ↔ Continuous (fun ω : Mat m n × (Lev m n r) ↦ F ω.1 ω.2) ∧
      ∃ K B : ℝ, 0 ≤ K ∧ 0 ≤ B ∧ ∀ G U, |F G U| ≤ K * Real.exp (B * tailL1Norm k G U) := Iff.rfl

section TailExpBoundAlgebra
variable {m n r k k₁ k₂ : ℕ} {F F₁ F₂ : CFn m n r}

lemma HasTailExpBound.continuous (hF : HasTailExpBound k F) :
    Continuous (fun ω : Mat m n × (Lev m n r) ↦ F ω.1 ω.2) := hF.1
lemma HasTailExpBound.continuous_update (hF : HasTailExpBound k F) (G U) (idx : Fin (r + 1)) :
    Continuous (fun uk : LevelSample m n ↦ F G (Function.update U idx uk)) :=
  hF.continuous.comp <| (continuous_snd.comp (continuous_update_triple idx)).comp <|
    (continuous_const (y := ((0 : ℝ), G, U))).prodMk continuous_id
lemma HasTailExpBound.mono (hk : k₁ ≤ k₂) (hF : HasTailExpBound k₂ F) : HasTailExpBound k₁ F := by
  obtain ⟨hc, K, B, hK, hB, hb⟩ := hF; refine ⟨hc, K, B, hK, hB, fun G U ↦ (hb G U).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (tailL1Norm_antitone hk G U) hB)) hK
lemma HasTailExpBound.of_abs_le (k : ℕ)
    (hc : Continuous (fun ω : Mat m n × (Lev m n r) ↦ F ω.1 ω.2)) {M : ℝ}
    (hb : ∀ G U, |F G U| ≤ M) : HasTailExpBound k F :=
  ⟨hc, max M 0, 0, le_max_right _ _, le_rfl, fun G U ↦ by
    rw [zero_mul, Real.exp_zero, mul_one]; exact (hb G U).trans (le_max_left M 0)⟩
lemma HasTailExpBound.const (k : ℕ) (c : ℝ) :
    HasTailExpBound k (fun (_ : Mat m n) (_ : Lev m n r) ↦ c) :=
  HasTailExpBound.of_abs_le k continuous_const fun _ _ ↦ le_rfl
lemma HasTailExpBound.add (h₁ : HasTailExpBound k F₁) (h₂ : HasTailExpBound k F₂) :
    HasTailExpBound k (fun G U ↦ F₁ G U + F₂ G U) := by
  obtain ⟨hc₁, K₁, B₁, hK₁, hB₁, hb₁⟩ := h₁; obtain ⟨hc₂, K₂, B₂, hK₂, _, hb₂⟩ := h₂
  refine ⟨hc₁.add hc₂, K₁ + K₂, max B₁ B₂, add_nonneg hK₁ hK₂, le_max_of_le_left hB₁, fun G U ↦ ?_⟩
  have hL := tailL1Norm_nonneg k G U
  have he₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left B₁ B₂) hL)
  have he₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right B₁ B₂) hL)
  exact (abs_add_le _ _).trans <| (add_le_add ((hb₁ G U).trans (mul_le_mul_of_nonneg_left he₁ hK₁))
    ((hb₂ G U).trans (mul_le_mul_of_nonneg_left he₂ hK₂))).trans_eq (by ring)
lemma HasTailExpBound.neg (h : HasTailExpBound k F) : HasTailExpBound k (fun G U ↦ -F G U) := by
  obtain ⟨hc, K, B, hK, hB, hb⟩ := h; exact ⟨hc.neg, K, B, hK, hB, fun G U ↦ by simpa using hb G U⟩
lemma HasTailExpBound.sub (h₁ : HasTailExpBound k F₁) (h₂ : HasTailExpBound k F₂) :
    HasTailExpBound k (fun G U ↦ F₁ G U - F₂ G U) := by simpa [sub_eq_add_neg] using h₁.add h₂.neg
lemma HasTailExpBound.mul (h₁ : HasTailExpBound k F₁) (h₂ : HasTailExpBound k F₂) :
    HasTailExpBound k (fun G U ↦ F₁ G U * F₂ G U) := by
  obtain ⟨hc₁, K₁, B₁, hK₁, hB₁, hb₁⟩ := h₁; obtain ⟨hc₂, K₂, B₂, hK₂, hB₂, hb₂⟩ := h₂
  refine ⟨hc₁.mul hc₂, K₁ * K₂, B₁ + B₂, mul_nonneg hK₁ hK₂, add_nonneg hB₁ hB₂, fun G U ↦ ?_⟩
  exact (abs_mul _ _).trans_le <| (mul_le_mul (hb₁ G U) (hb₂ G U) (abs_nonneg _)
    (mul_nonneg hK₁ (Real.exp_pos _).le)).trans_eq (by rw [add_mul, Real.exp_add]; ring)
lemma HasTailExpBound.const_mul (c : ℝ) (h : HasTailExpBound k F) :
    HasTailExpBound k (fun G U ↦ c * F G U) := (HasTailExpBound.const k c).mul h
lemma HasTailExpBound.finset_sum {ι : Type*} (s : Finset ι) {F : ι → CFn m n r}
    (h : ∀ i ∈ s, HasTailExpBound k (F i)) : HasTailExpBound k (fun G U ↦ ∑ i ∈ s, F i G U) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using HasTailExpBound.const k 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
lemma HasTailExpBound.finset_prod {ι : Type*} (s : Finset ι) {F : ι → CFn m n r}
    (h : ∀ i ∈ s, HasTailExpBound k (F i)) : HasTailExpBound k (fun G U ↦ ∏ i ∈ s, F i G U) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using HasTailExpBound.const k 1
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma tailL1Norm_zero_update_le (idx : Fin (r + 1)) (G : Mat m n) (U : Lev m n r)
    (uk : LevelSample m n) :
    tailL1Norm 0 G (Function.update U idx uk) ≤ tailL1Norm 0 G U + levelL1Norm uk := by
  simp only [tailL1Norm_zero]
  have hle : (∑ c : Fin (r + 1), levelL1Norm (Function.update U idx uk c)) ≤
      ∑ c : Fin (r + 1), (levelL1Norm (U c) + if c = idx then levelL1Norm uk else 0) :=
    Finset.sum_le_sum fun c _ ↦ by by_cases hc : c = idx <;> simp [hc, levelL1Norm_nonneg]
  linarith [show (∑ c, levelL1Norm (Function.update U idx uk c)) ≤ (∑ c, levelL1Norm (U c)) +
    levelL1Norm uk by simpa [Finset.sum_add_distrib, Fintype.sum_ite_eq'] using hle]

private lemma integrable_level_of_tail (p q : Fin (r + 2) → ℝ) (idx : Fin (r + 1))
    (G : Mat m n) (U : Lev m n r)
    (ht : ∀ uk, tailL1Norm k₁ G (Function.update U idx uk) ≤ tailL1Norm k₂ G U + levelL1Norm uk)
    (hF : HasTailExpBound k₁ F) :
    Integrable (fun uk ↦ F G (Function.update U idx uk)) (levelMeasure m n p q idx) := by
  have hcont := hF.continuous_update G U idx; obtain ⟨_, K, B, hK, hB, hb⟩ := hF
  refine ((integrable_exp_levelL1Norm p q idx B).const_mul
    (K * Real.exp (B * tailL1Norm k₂ G U))).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs]; exact (hb G _).trans <| (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (ht u) hB)) hK).trans_eq (by rw [mul_add, Real.exp_add, mul_assoc])

lemma HasTailExpBound.integrable_level_eq {idx : Fin (r + 1)} (hidx : idx.1 = k)
    (p q : Fin (r + 2) → ℝ) (hF : HasTailExpBound k F) (G U) :
    Integrable (fun uk ↦ F G (Function.update U idx uk)) (levelMeasure m n p q idx) :=
  integrable_level_of_tail (k₂ := k + 1) p q idx G U (fun u ↦ (tailL1Norm_update_eq hidx G U u).le)
    hF
lemma HasTailExpBound.integrable_level (p q : Fin (r + 2) → ℝ) (idx : Fin (r + 1))
    (hF : HasTailExpBound 0 F) (G U) :
    Integrable (fun uk ↦ F G (Function.update U idx uk)) (levelMeasure m n p q idx) :=
  integrable_level_of_tail (k₂ := 0) p q idx G U (tailL1Norm_zero_update_le idx G U) hF
lemma HasTailExpBound.integrable_outer (p q : Fin (r + 2) → ℝ) (hF : HasTailExpBound k F) :
    Integrable (fun ω : Mat m n × LevelSample m n ↦ F ω.1 (Function.update 0 (Fin.last r) ω.2))
      ((matrixStdGaussian m n).prod (levelMeasure m n p q (Fin.last r))) := by
  obtain ⟨hc, K, B, _, _, hb⟩ := hF
  have ho := hc.comp <| (continuous_snd.comp (continuous_update_triple (Fin.last r))).comp <|
    (((continuous_const (y := (0 : ℝ))).prodMk (continuous_fst.prodMk
      (continuous_const (y := (0 : Lev m n r))))).prodMk continuous_snd)
  exact ((integrable_exp_tailL1Norm_outer p q k B).const_mul K).mono' ho.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω.1 _)
end TailExpBoundAlgebra

section TailExpBoundConcrete
variable {I₁ I₂ : Type*} {n m r : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))

/-- Arbitrary real powers `(zetaCascade ... k hk G U) ^ α` satisfy `HasTailExpBound k`. -/
theorem hasTailExpBound_zetaCascade_rpow [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂]
    (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ) (k : ℕ) (hk : k ≤ r) (α : ℝ) :
    HasTailExpBound k (fun G U ↦ (zetaCascade x y p q mVec β s t k hk G U) ^ α) := by
  obtain ⟨c, C, B, hc, hC, hB, hb⟩ := zetaCascade_exp_bounds x y p q mVec β s t k hk
  have hcont := ((continuous_zetaCascade x y p q mVec β s k hk).comp
    (continuous_const.prodMk continuous_id)).rpow_const (p := α)
    fun _ ↦ Or.inl (zetaCascade_pos x y p q mVec β s t k hk _ _).ne'
  refine ⟨hcont, max (c ^ α) (C ^ α), |α| * B, (Real.rpow_pos_of_pos hc α).le.trans
    (le_max_left _ _), mul_nonneg (abs_nonneg α) hB, fun G U ↦ ?_⟩
  rw [abs_of_pos (Real.rpow_pos_of_pos (zetaCascade_pos x y p q mVec β s t k hk G U) α)]
  exact (rpow_exp_bounds hc hC (hb G U).1 (hb G U).2 α).2

lemma hasTailExpBound_boltzmannWeight (β t : ℝ) (i₁ : I₁) (i₂ : I₂) :
    HasTailExpBound 0 (fun G (U : Lev m n r) ↦ boltzmannWeight x y β t G U i₁ i₂) := by
  convert hasTailExpBound_zetaCascade_rpow (fun _ : Unit ↦ x i₁) (fun _ : Unit ↦ y i₂)
    0 0 0 β 1 t 0 (Nat.zero_le r) 1 using 1
  ext; simp [zetaCascade_zero, partitionZ_def, innerPartition_def, boltzmannWeight_def,
    bilinearProcess_def]
lemma hasTailExpBound_innerPartition [Fintype I₂] (β t : ℝ) (i₁ : I₁) :
    HasTailExpBound 0 (fun G (U : Lev m n r) ↦ innerPartition x y β t G U i₁) := by
  simp_rw [innerPartition_def]
  exact HasTailExpBound.finset_sum Finset.univ fun i₂ _ ↦
    hasTailExpBound_boltzmannWeight x y β t i₁ i₂
lemma hasTailExpBound_innerPartition_rpow [Fintype I₂] [Nonempty I₂] (β t : ℝ) (i₁ : I₁) (α : ℝ) :
    HasTailExpBound 0 (fun G (U : Lev m n r) ↦ (innerPartition x y β t G U i₁) ^ α) := by
  convert hasTailExpBound_zetaCascade_rpow (fun _ : Unit ↦ x i₁) y 0 0 0 β 1 t 0 (Nat.zero_le r) α
    using 1
  ext; simp [zetaCascade_zero, partitionZ_def, innerPartition_def, boltzmannWeight_def,
    bilinearProcess_def]
lemma hasTailExpBound_partitionZ [Fintype I₁] [Fintype I₂] [Nonempty I₂] (β s t : ℝ) :
    HasTailExpBound 0 (fun G (U : Lev m n r) ↦ partitionZ x y β s t G U) := by
  simp_rw [partitionZ_def]
  exact HasTailExpBound.finset_sum Finset.univ fun i₁ _ ↦
    hasTailExpBound_innerPartition_rpow x y β t i₁ s
lemma hasTailExpBound_gamma0 [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂]
    (β s t : ℝ) (i₁ : I₁) (i₂ : I₂) :
    HasTailExpBound 0 (fun G (U : Lev m n r) ↦ gamma0 x y β s t G U i₁ i₂) := by
  have h1 := (hasTailExpBound_innerPartition_rpow (r := r) x y β t i₁ s).mul
    (hasTailExpBound_zetaCascade_rpow x y 0 0 0 β s t 0 (Nat.zero_le r) (-1))
  have h2 := (hasTailExpBound_boltzmannWeight (r := r) x y β t i₁ i₂).mul
    (hasTailExpBound_innerPartition_rpow (r := r) x y β t i₁ (-1))
  convert h1.mul h2 using 1; ext
  simp [gamma0_def, zetaCascade_zero, div_eq_mul_inv, Real.rpow_neg_one]
lemma hasTailExpBound_gamma02Base [Fintype I₁] [Nonempty I₁] [Fintype I₂] [Nonempty I₂]
    (β s t : ℝ) (i₁ : I₁) (i₂ p₂ : I₂) :
    HasTailExpBound 0 (fun G (U : Lev m n r) ↦ gamma02Base x y β s t G U i₁ i₂ p₂) := by
  have h := (hasTailExpBound_gamma0 (r := r) x y β s t i₁ i₂).mul
    ((hasTailExpBound_boltzmannWeight (r := r) x y β t i₁ p₂).mul
      (hasTailExpBound_innerPartition_rpow (r := r) x y β t i₁ (-1)))
  convert h using 1; ext; simp [gamma02Base_def, div_eq_mul_inv, Real.rpow_neg_one]
end TailExpBoundConcrete

section TailExpBoundCoords
variable {m n r : ℕ}

private lemma hasTailExpBound_of_le_tailL1Norm {F : CFn m n r}
    (hc : Continuous (fun ω : Mat m n × (Lev m n r) ↦ F ω.1 ω.2))
    (hle : ∀ G U, |F G U| ≤ tailL1Norm 0 G U) : HasTailExpBound 0 F :=
  ⟨hc, 1, 1, zero_le_one, zero_le_one, fun G U ↦ by
    simpa using (hle G U).trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))⟩
private lemma levelL1Norm_le_tailL1Norm_zero (G : Mat m n) (U : Lev m n r) (c : Fin (r + 1)) :
    levelL1Norm (U c) ≤ tailL1Norm 0 G U := by
  rw [tailL1Norm_zero]; exact (Finset.single_le_sum (fun _ _ ↦ levelL1Norm_nonneg _)
    (Finset.mem_univ c)).trans (le_add_of_nonneg_left (matrixL1Norm_nonneg G))

lemma hasTailExpBound_matrixEntry (j : Fin m) (a : Fin n) :
    HasTailExpBound 0 (fun (G : Mat m n) (_ : Lev m n r) ↦ G j a) :=
  hasTailExpBound_of_le_tailL1Norm (by fun_prop) fun G _ ↦ by
    rw [tailL1Norm_zero, matrixL1Norm_def]
    exact ((Finset.single_le_sum (f := fun a' : Fin n ↦ |G j a'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ a)).trans (Finset.single_le_sum (f := fun j' : Fin m ↦ ∑ a', |G j' a'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ levelL1Norm_nonneg _))
lemma hasTailExpBound_levelFst (c : Fin (r + 1)) :
    HasTailExpBound 0 (fun (_ : Mat m n) (U : Lev m n r) ↦ (U c).1) :=
  hasTailExpBound_of_le_tailL1Norm (by fun_prop) fun G U ↦ (by
    rw [levelL1Norm_def]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      abs_nonneg ((U c).2.1.ofLp j), Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦
      abs_nonneg ((U c).2.2.ofLp a)] : |(U c).1| ≤ _).trans (levelL1Norm_le_tailL1Norm_zero G U c)
lemma hasTailExpBound_levelU2 (c : Fin (r + 1)) (j : Fin m) :
    HasTailExpBound 0 (fun (_ : Mat m n) (U : Lev m n r) ↦ (U c).2.1.ofLp j) :=
  hasTailExpBound_of_le_tailL1Norm (by fun_prop) fun G U ↦ ((Finset.single_le_sum
    (f := fun j' ↦ |(U c).2.1.ofLp j'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans (by
      rw [levelL1Norm_def]; linarith [abs_nonneg (U c).1, Finset.sum_nonneg fun a
        (_ : a ∈ Finset.univ) ↦ abs_nonneg ((U c).2.2.ofLp a)])).trans
    (levelL1Norm_le_tailL1Norm_zero G U c)
lemma hasTailExpBound_levelH (c : Fin (r + 1)) (a : Fin n) :
    HasTailExpBound 0 (fun (_ : Mat m n) (U : Lev m n r) ↦ (U c).2.2.ofLp a) :=
  hasTailExpBound_of_le_tailL1Norm (by fun_prop) fun G U ↦ ((Finset.single_le_sum
    (f := fun a' ↦ |(U c).2.2.ofLp a'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)).trans (by
      rw [levelL1Norm_def]; linarith [abs_nonneg (U c).1, Finset.sum_nonneg fun j
        (_ : j ∈ Finset.univ) ↦ abs_nonneg ((U c).2.1.ofLp j)])).trans
    (levelL1Norm_le_tailL1Norm_zero G U c)
end TailExpBoundCoords

/-! ### 3. Reweighting operators `phiOp`, `phiChain` and unnormalized `rawOp`, `rawChain` -/

private lemma hasTailExpBound_integral_update {m n r k₀ k₁ : ℕ}
    (p q : Fin (r + 2) → ℝ) (idx : Fin (r + 1))
    (htail : ∀ (G : Mat m n) (U : Lev m n r) uk,
      tailL1Norm k₀ G (Function.update U idx uk) ≤ tailL1Norm k₁ G U + levelL1Norm uk)
    {H : CFn m n r} (hH : HasTailExpBound k₀ H) :
    HasTailExpBound k₁ (fun G U ↦
      ∫ uk, H G (Function.update U idx uk) ∂levelMeasure m n p q idx) := by
  obtain ⟨hcontH, K, B, hK, hB, hbH⟩ := hH
  have hpair : Continuous (fun q' : (Mat m n × (Lev m n r)) × LevelSample m n ↦
      H q'.1.1 (Function.update q'.1.2 idx q'.2)) :=
    hcontH.comp <| (continuous_snd.comp (continuous_update_triple idx)).comp <|
      ((continuous_const (y := (0 : ℝ))).prodMk continuous_fst).prodMk continuous_snd
  have hcont : Continuous (fun ω : Mat m n × (Lev m n r) ↦
      ∫ uk, H ω.1 (Function.update ω.2 idx uk) ∂levelMeasure m n p q idx) := by
    rw [continuous_iff_continuousAt]; intro x₀; let L₀ : ℝ := tailL1Norm k₁ x₀.1 x₀.2 + 1
    have hnhds := ((continuous_tailL1Norm (m := m) (n := n) (r := r) k₁).continuousAt
      (x := x₀)).eventually (Iic_mem_nhds (lt_add_one (tailL1Norm k₁ x₀.1 x₀.2)))
    refine continuousAt_of_dominated
      (bound := fun uk ↦ (K * Real.exp (B * L₀)) * Real.exp (B * levelL1Norm uk))
      (Eventually.of_forall fun _ ↦
        (hpair.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (hnhds.mono fun x hx ↦ ae_of_all _ fun uk ↦ ?_)
      ((integrable_exp_levelL1Norm p q idx B).const_mul _)
      (ae_of_all _ fun _ ↦ (hpair.comp (continuous_id.prodMk continuous_const)).continuousAt)
    rw [Real.norm_eq_abs]; exact (hbH _ _).trans <| (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ((htail x.1 x.2 uk).trans (add_le_add hx le_rfl)) hB))
      hK).trans_eq (by rw [mul_add, Real.exp_add, mul_assoc])
  let m_hi : ℝ := ∫ uk, Real.exp (B * levelL1Norm uk) ∂levelMeasure m n p q idx
  refine ⟨hcont, K * m_hi, B, mul_nonneg hK (integral_nonneg fun _ ↦ (Real.exp_pos _).le), hB,
    fun G U ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_exp_levelL1Norm p q idx B).const_mul
    (K * Real.exp (B * tailL1Norm k₁ G U))) (ae_of_all _ fun uk ↦ ?_)).trans_eq
    (by dsimp only [m_hi]; rw [integral_const_mul]; ring)
  rw [Real.norm_eq_abs]; exact (hbH G _).trans <| (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (htail G U uk) hB)) hK).trans_eq
    (by rw [mul_add, Real.exp_add, ← mul_assoc])

section PhiOpAndChain
variable {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
  (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)

local notation "ζC" => zetaCascade x y p q mVec β s t
local notation "ΦOp" => Papers.arxiv_2311_18092.phiOp x y p q mVec β s t
local notation "ΦCh" => Papers.arxiv_2311_18092.phiChain x y p q mVec β s t
local notation "Φ0" => Papers.arxiv_2311_18092.phiChain_zero x y p q mVec β s t
local notation "Φs" => Papers.arxiv_2311_18092.phiChain_succ x y p q mVec β s t

lemma phiOp_const_mul {k : ℕ} (hk : k < r) (c : ℝ) (F) (G U) :
    ΦOp k hk (fun G' U' ↦ c * F G' U') G U = c * ΦOp k hk F G U := by
  rw [phiOp_def, phiOp_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
lemma phiChain_of_lt {a b : ℕ} (hba : b ≤ a) (hb : b ≤ r) (F) : ΦCh a b hb F = F := by
  cases b with | zero => rfl | succ b => rw [phiChain_succ]; simp [Nat.not_le.mpr hba]
lemma phiChain_succ_of_le {a b : ℕ} (hab : a ≤ b) (hb : b + 1 ≤ r) (F) :
    ΦCh a (b + 1) hb F = ΦOp b hb (ΦCh a b (Nat.le_of_succ_le hb) F) := by
  rw [phiChain_succ]; simp only [hab, ↓reduceIte]

/-- Semigroup splitting of `phiChain` at an intermediate level `c` (`a ≤ c ≤ b`). -/
theorem phiChain_split {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ r) (F) :
    ΦCh c b hb (ΦCh a c (hcb.trans hb) F) = ΦCh a b hb F := ch_split Φ0 Φs hac hcb hb F

lemma phiChain_step_low {a b : ℕ} (hab : a < b) (hb : b ≤ r) (ha : a < r := hab.trans_le hb) (F) :
    ΦCh a b hb F = ΦCh (a + 1) b hb (ΦOp a ha F) := by
  rw [← phiChain_split x y p q mVec β s t (Nat.le_succ a) hab hb F,
    phiChain_succ_of_le x y p q mVec β s t le_rfl ha, phiChain_self]
lemma phiChain_const_mul (a b : ℕ) (hb : b ≤ r) (c : ℝ) (F) (G U) :
    ΦCh a b hb (fun G' U' ↦ c * F G' U') G U = c * ΦCh a b hb F G U := by
  induction b generalizing G U with
  | zero => rfl
  | succ b ih =>
    rw [phiChain_succ, phiChain_succ]; split_ifs
    · rw [show ΦCh a b _ (fun G' U' ↦ c * F G' U') = fun G' U' ↦ c * ΦCh a b _ F G' U' from
        by ext; apply ih, phiOp_const_mul]
    · rfl

/-- Single-level unnormalized moment operator $\mathbb{E}_{\mathcal{U}_{k+1}}[\zeta_k^{m_{k+1} /
m_k - 1} F]$ (`k < r`). -/
noncomputable def rawOp (k : ℕ) (hk : k < r) (F : CFn m n r) (G : Mat m n) (U : Lev m n r) : ℝ :=
  let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  ∫ uk, (ζC k hk.le G (Function.update U idx uk)) ^ (mVec idx.succ / mVec idx.castSucc - 1) *
    F G (Function.update U idx uk) ∂levelMeasure m n p q idx

lemma rawOp_def (k : ℕ) (hk : k < r) (F) (G U) :
    rawOp x y p q mVec β s t k hk F G U =
      let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
      ∫ uk, (ζC k hk.le G (Function.update U idx uk)) ^ (mVec idx.succ / mVec idx.castSucc - 1) *
        F G (Function.update U idx uk) ∂levelMeasure m n p q idx := rfl

/-- Decreasing product of unnormalized moment operators `rawOp` from `a` to `b` (`b ≤ r`). -/
noncomputable def rawChain (a : ℕ) : (b : ℕ) → b ≤ r → CFn m n r → CFn m n r
  | 0, _, F => F
  | b + 1, hb, F =>
      if a ≤ b then rawOp x y p q mVec β s t b hb (rawChain a b (Nat.le_of_succ_le hb) F) else F

local notation "ROp" => Papers.arxiv_2311_18092.rawOp x y p q mVec β s t
local notation "RCh" => Papers.arxiv_2311_18092.rawChain x y p q mVec β s t

@[simp] lemma rawChain_zero (a : ℕ) (hb : 0 ≤ r) (F) : RCh a 0 hb F = F := rfl
lemma rawChain_succ (a b : ℕ) (hb : b + 1 ≤ r) (F) :
    RCh a (b + 1) hb F = if a ≤ b then ROp b hb (RCh a b (Nat.le_of_succ_le hb) F) else F := rfl

local notation "R0" => Papers.arxiv_2311_18092.rawChain_zero x y p q mVec β s t
local notation "Rs" => Papers.arxiv_2311_18092.rawChain_succ x y p q mVec β s t

lemma rawChain_self (b : ℕ) (hb : b ≤ r) (F) : RCh b b hb F = F := ch_self R0 Rs b hb F
lemma rawChain_of_lt {a b : ℕ} (hba : b ≤ a) (hb : b ≤ r) (F) : RCh a b hb F = F := by
  cases b with | zero => rfl | succ b => rw [rawChain_succ]; simp [Nat.not_le.mpr hba]
lemma rawChain_succ_of_le {a b : ℕ} (hab : a ≤ b) (hb : b + 1 ≤ r) (F) :
    RCh a (b + 1) hb F = ROp b hb (RCh a b (Nat.le_of_succ_le hb) F) := by
  rw [rawChain_succ]; simp only [hab, ↓reduceIte]
lemma isLevelInvariant_rawOp {k : ℕ} (hk : k < r) {F} (hF : IsLevelInvariant k F) :
    IsLevelInvariant (k + 1) (ROp k hk F) := by
  intro idx hidx G U uk; rw [rawOp_def, rawOp_def]
  refine integral_congr_ae (ae_of_all _ fun _ ↦ ?_); dsimp only
  by_cases hEq : idx = ⟨k, Nat.lt_succ_of_lt hk⟩; · rw [← hEq, Function.update_idem]
  · have hlt : idx.1 < k := by have : idx.1 ≠ k := Fin.val_ne_of_ne hEq; omega
    rw [Function.update_comm hEq,
      zetaCascade_update_of_lt x y p q mVec β s t hk.le hlt G _ uk, hF idx hlt G _ uk]
lemma isLevelInvariant_rawChain {a b : ℕ} (hab : a ≤ b) (hb : b ≤ r) {F}
    (hF : IsLevelInvariant a F) : IsLevelInvariant b (RCh a b hb F) :=
  ch_upgrade IsLevelInvariant R0 Rs (fun _ hk _ ↦ isLevelInvariant_rawOp x y p q mVec β s t hk)
    hab hb hF
lemma rawChain_split {a c b : ℕ} (hac : a ≤ c) (hcb : c ≤ b) (hb : b ≤ r) (F) :
    RCh c b hb (RCh a c (hcb.trans hb) F) = RCh a b hb F := ch_split R0 Rs hac hcb hb F
lemma rawChain_step_low {a b : ℕ} (hab : a < b) (hb : b ≤ r) (ha : a < r := hab.trans_le hb) (F) :
    RCh a b hb F = RCh (a + 1) b hb (ROp a ha F) := by
  rw [← rawChain_split x y p q mVec β s t (Nat.le_succ a) hab hb F,
    rawChain_succ_of_le x y p q mVec β s t le_rfl ha, rawChain_self]

section NonemptyPhiAndRaw
variable [Nonempty I₁] [Nonempty I₂]

local notation "ζpos" => zetaCascade_pos x y p q mVec β s t
local notation "ζrpow" => hasTailExpBound_zetaCascade_rpow x y p q mVec β s t

lemma phiOp_weight_pos {k : ℕ} (hk : k < r) (G U uk) :
    let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    0 < (ζC k hk.le G (Function.update U idx uk)) ^ (mVec idx.succ / mVec idx.castSucc) /
      ζC (k + 1) hk G U :=
  div_pos (Real.rpow_pos_of_pos (ζpos k hk.le G _) _) (ζpos (k + 1) hk G U)

/-- Unit-mass normalization of the single-level tilting density in `phiOp`. -/
theorem integral_phiOp_weight_eq_one {k : ℕ} (hk : k < r) (G U) :
    let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    ∫ uk, (ζC k hk.le G (Function.update U idx uk)) ^ (mVec idx.succ / mVec idx.castSucc) /
      ζC (k + 1) hk G U ∂levelMeasure m n p q idx = 1 := by
  dsimp only; rw [integral_div, ← zetaCascade_succ]; exact div_self (ζpos (k + 1) hk G U).ne'

lemma hasTailExpBound_phiOp_weight {k : ℕ} (hk : k < r) :
    let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    HasTailExpBound k (fun G U ↦
      (ζC k hk.le G U) ^ (mVec idx.succ / mVec idx.castSucc) / ζC (k + 1) hk G U) := by
  dsimp only; let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  convert (ζrpow k hk.le (mVec idx.succ / mVec idx.castSucc)).mul
    ((ζrpow (k + 1) hk (-1)).mono (Nat.le_succ k)) using 1
  ext; rw [div_eq_mul_inv, Real.rpow_neg_one]

private lemma integrable_phiOp_integrand {k : ℕ} (hk : k < r) {F} (hF : HasTailExpBound 0 F) (G U) :
    let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    Integrable (fun uk ↦ ((ζC k hk.le G (Function.update U idx uk)) ^
        (mVec idx.succ / mVec idx.castSucc) / ζC (k + 1) hk G U) * F G (Function.update U idx uk))
      (levelMeasure m n p q idx) := by
  dsimp only; let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  have hnum := ((ζrpow k hk.le (mVec idx.succ / mVec idx.castSucc)).mono (Nat.zero_le k)).mul hF
  exact ((hnum.integrable_level p q idx G U).div_const (ζC (k + 1) hk G U)).congr
    (ae_of_all _ fun _ ↦ by dsimp only [idx]; ring)

lemma phiOp_const {k : ℕ} (hk : k < r) (c : ℝ) (G U) : ΦOp k hk (fun _ _ ↦ c) G U = c := by
  rw [phiOp_def]; dsimp only
  simp_rw [mul_comm _ c]; rw [integral_const_mul, integral_phiOp_weight_eq_one, mul_one]
lemma phiOp_add {k : ℕ} (hk : k < r) {F₁ F₂}
    (h₁ : HasTailExpBound 0 F₁) (h₂ : HasTailExpBound 0 F₂) (G U) :
    ΦOp k hk (fun G' U' ↦ F₁ G' U' + F₂ G' U') G U = ΦOp k hk F₁ G U + ΦOp k hk F₂ G U := by
  rw [phiOp_def, phiOp_def, phiOp_def]; dsimp only; simp_rw [mul_add]
  exact integral_add (integrable_phiOp_integrand x y p q mVec β s t hk h₁ G U)
    (integrable_phiOp_integrand x y p q mVec β s t hk h₂ G U)
lemma phiOp_sub {k : ℕ} (hk : k < r) {F₁ F₂}
    (h₁ : HasTailExpBound 0 F₁) (h₂ : HasTailExpBound 0 F₂) (G U) :
    ΦOp k hk (fun G' U' ↦ F₁ G' U' - F₂ G' U') G U = ΦOp k hk F₁ G U - ΦOp k hk F₂ G U := by
  simp_rw [sub_eq_add_neg]; rw [phiOp_add x y p q mVec β s t hk h₁ h₂.neg]
  simpa [neg_one_mul] using congrArg (ΦOp k hk F₁ G U + ·)
    (phiOp_const_mul x y p q mVec β s t hk (-1) F₂ G U)
lemma phiOp_finset_sum {ι : Type*} {k : ℕ} (hk : k < r) (s' : Finset ι) {F : ι → CFn m n r}
    (hF : ∀ i ∈ s', HasTailExpBound 0 (F i)) (G U) :
    ΦOp k hk (fun G' U' ↦ ∑ i ∈ s', F i G' U') G U = ∑ i ∈ s', ΦOp k hk (F i) G U := by
  classical induction s' using Finset.induction_on with
  | empty => simpa using phiOp_const x y p q mVec β s t hk 0 G U
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]; rw [phiOp_add x y p q mVec β s t hk
      (hF a (Finset.mem_insert_self a s')) (HasTailExpBound.finset_sum s' fun i hi ↦
        hF i (Finset.mem_insert_of_mem hi)), ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]
lemma phiOp_nonneg {k : ℕ} (hk : k < r) {F} (hF : ∀ G' U', 0 ≤ F G' U') (G U) :
    0 ≤ ΦOp k hk F G U := by
  rw [phiOp_def]; exact integral_nonneg fun uk ↦
    mul_nonneg (phiOp_weight_pos x y p q mVec β s t hk G U uk).le (hF _ _)
lemma phiOp_mono {k : ℕ} (hk : k < r) {F₁ F₂}
    (h₁ : HasTailExpBound 0 F₁) (h₂ : HasTailExpBound 0 F₂) (hle : ∀ G' U', F₁ G' U' ≤ F₂ G' U')
    (G U) : ΦOp k hk F₁ G U ≤ ΦOp k hk F₂ G U := by
  have h0 := phiOp_nonneg x y p q mVec β s t hk
    (F := fun G' U' ↦ F₂ G' U' - F₁ G' U') (fun G' U' ↦ sub_nonneg.mpr (hle G' U')) G U
  rw [phiOp_sub x y p q mVec β s t hk h₂ h₁] at h0; linarith
lemma abs_phiOp_le_of_abs_le {k : ℕ} (hk : k < r) {F} {M : ℝ}
    (hb : ∀ G' U', |F G' U'| ≤ M) (G U) : |ΦOp k hk F G U| ≤ M := by
  have hw_int := integrable_phiOp_integrand x y p q mVec β s t hk (HasTailExpBound.const 0 M) G U
  dsimp only at hw_int; rw [phiOp_def, ← Real.norm_eq_abs]; dsimp only
  refine (norm_integral_le_of_norm_le hw_int (ae_of_all _ fun uk ↦ ?_)).trans_eq
    (by rw [integral_mul_const, integral_phiOp_weight_eq_one, one_mul])
  have hw := (phiOp_weight_pos x y p q mVec β s t hk G U uk).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]; exact mul_le_mul_of_nonneg_left (hb _ _) hw

lemma HasTailExpBound.rawOp {k : ℕ} (hk : k < r) {F} (hF : HasTailExpBound k F) :
    HasTailExpBound (k + 1) (ROp k hk F) := by
  let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  exact hasTailExpBound_integral_update (k₀ := k) (k₁ := k + 1) p q idx
    (fun G U u ↦ (tailL1Norm_update_eq (rfl : idx.1 = k) G U u).le)
    ((ζrpow k hk.le (mVec idx.succ / mVec idx.castSucc - 1)).mul hF)

/-- Normalization bridge: dividing `rawOp ... k hk F` by `zetaCascade ... (k + 1)` yields `phiOp`
applied to `F / zetaCascade ... k`. -/
theorem rawOp_div_zetaCascade {k : ℕ} (hk : k < r) (F) (G U) :
    ROp k hk F G U / ζC (k + 1) hk G U = ΦOp k hk (fun G' U' ↦ F G' U' / ζC k hk.le G' U') G U := by
  rw [rawOp_def, phiOp_def, ← integral_div]; refine integral_congr_ae (ae_of_all _ fun uk ↦ ?_)
  dsimp only; rw [Real.rpow_sub_one (ζpos k hk.le G _).ne']; ring

/-- Normalization bridge for chains: dividing `rawChain ... a b hb F` by `zetaCascade ... b` yields
`phiChain ... a b hb` applied to `F / zetaCascade ... a`. -/
theorem rawChain_div_zetaCascade {a b : ℕ} (hab : a ≤ b) (hb : b ≤ r) (F) (G U) :
    RCh a b hb F G U / ζC b hb G U =
      ΦCh a b hb (fun G' U' ↦ F G' U' / ζC a (hab.trans hb) G' U') G U := by
  induction b generalizing G U with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hab; rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [rawChain_self, phiChain_self]
    · have hab' := Nat.le_of_lt_succ hlt
      rw [rawChain_succ_of_le x y p q mVec β s t hab' hb,
        phiChain_succ_of_le x y p q mVec β s t hab' hb, rawOp_div_zetaCascade]
      congr 1; ext G' U'; exact ih hab' (Nat.le_of_succ_le hb) G' U'

private lemma hasTailExpBound_phiOp_aux {k k₀ k₁ : ℕ} (hk : k < r) (hk₀ : k₀ ≤ k)
    (hk₁ : k₁ ≤ k + 1)
    (ht : ∀ (G : Mat m n) (U : Lev m n r) u,
      tailL1Norm k₀ G (Function.update U ⟨k, Nat.lt_succ_of_lt hk⟩ u) ≤
        tailL1Norm k₁ G U + levelL1Norm u)
    {F} (hF : HasTailExpBound k₀ F) : HasTailExpBound k₁ (ΦOp k hk F) := by
  let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  have hi := hasTailExpBound_integral_update p q idx ht
    (((ζrpow k hk.le (mVec idx.succ / mVec idx.castSucc)).mono hk₀).mul hF)
  convert ((ζrpow (k + 1) hk (-1)).mono hk₁).mul hi using 1; ext G U; rw [phiOp_def]
  dsimp only [idx]
  simp_rw [div_eq_mul_inv, mul_comm _ (ζC (k + 1) hk G U)⁻¹, mul_assoc, integral_const_mul,
    Real.rpow_neg_one]

lemma HasTailExpBound.phiOp {k : ℕ} (hk : k < r) {F} (hF : HasTailExpBound k F) :
    HasTailExpBound (k + 1) (ΦOp k hk F) :=
  hasTailExpBound_phiOp_aux x y p q mVec β s t hk le_rfl le_rfl
    (fun G U u ↦ (tailL1Norm_update_eq (rfl : (⟨k, _⟩ : Fin (r + 1)).1 = k) G U u).le) hF
lemma HasTailExpBound.phiOp_zero {k : ℕ} (hk : k < r) {F} (hF : HasTailExpBound 0 F) :
    HasTailExpBound 0 (ΦOp k hk F) :=
  hasTailExpBound_phiOp_aux x y p q mVec β s t hk (Nat.zero_le _) (Nat.zero_le _)
    (tailL1Norm_zero_update_le _) hF
lemma HasTailExpBound.phiChain {a b : ℕ} (hab : a ≤ b) (hb : b ≤ r) {F} (hF : HasTailExpBound a F) :
    HasTailExpBound b (ΦCh a b hb F) :=
  ch_upgrade HasTailExpBound Φ0 Φs (fun _ hk _ h ↦ h.phiOp x y p q mVec β s t hk) hab hb hF
lemma HasTailExpBound.phiChain_zero (a b : ℕ) (hb : b ≤ r) {F} (hF : HasTailExpBound 0 F) :
    HasTailExpBound 0 (ΦCh a b hb F) :=
  ch_pres (HasTailExpBound 0) Φ0 Φs (fun _ hk _ h ↦ h.phiOp_zero x y p q mVec β s t hk) a b hb hF
lemma HasTailExpBound.rawChain {a b : ℕ} (hab : a ≤ b) (hb : b ≤ r) {F} (hF : HasTailExpBound a F) :
    HasTailExpBound b (RCh a b hb F) :=
  ch_upgrade HasTailExpBound R0 Rs (fun _ hk _ h ↦ h.rawOp x y p q mVec β s t hk) hab hb hF

lemma phiChain_const (a b : ℕ) (hb : b ≤ r) (c : ℝ) (G U) : ΦCh a b hb (fun _ _ ↦ c) G U = c :=
  ch_pres (fun H ↦ ∀ G' U', H G' U' = c) Φ0 Φs
    (fun _ _ H hH _ _ ↦ by rw [show H = fun _ _ ↦ c from by ext a b; exact hH a b, phiOp_const])
    a b hb (fun _ _ ↦ rfl) G U
lemma phiChain_add (a b : ℕ) (hb : b ≤ r) {F₁ F₂}
    (h₁ : HasTailExpBound 0 F₁) (h₂ : HasTailExpBound 0 F₂) (G U) :
    ΦCh a b hb (fun G' U' ↦ F₁ G' U' + F₂ G' U') G U = ΦCh a b hb F₁ G U + ΦCh a b hb F₂ G U := by
  induction b generalizing G U with
  | zero => rfl
  | succ b ih =>
    rw [phiChain_succ, phiChain_succ, phiChain_succ]; split_ifs
    · have hb' := Nat.le_of_succ_le hb
      rw [show ΦCh a b hb' (fun G' U' ↦ F₁ G' U' + F₂ G' U') =
        fun G' U' ↦ ΦCh a b hb' F₁ G' U' + ΦCh a b hb' F₂ G' U' from by ext; apply ih,
        phiOp_add x y p q mVec β s t hb (h₁.phiChain_zero x y p q mVec β s t a b hb')
          (h₂.phiChain_zero x y p q mVec β s t a b hb')]
    · rfl
lemma phiChain_sub (a b : ℕ) (hb : b ≤ r) {F₁ F₂}
    (h₁ : HasTailExpBound 0 F₁) (h₂ : HasTailExpBound 0 F₂) (G U) :
    ΦCh a b hb (fun G' U' ↦ F₁ G' U' - F₂ G' U') G U = ΦCh a b hb F₁ G U - ΦCh a b hb F₂ G U := by
  simp_rw [sub_eq_add_neg]; rw [phiChain_add x y p q mVec β s t a b hb h₁ h₂.neg]
  simpa [neg_one_mul] using congrArg (ΦCh a b hb F₁ G U + ·)
    (phiChain_const_mul x y p q mVec β s t a b hb (-1) F₂ G U)
lemma phiChain_finset_sum {ι : Type*} (a b : ℕ) (hb : b ≤ r) (s' : Finset ι) {F : ι → CFn m n r}
    (hF : ∀ i ∈ s', HasTailExpBound 0 (F i)) (G U) :
    ΦCh a b hb (fun G' U' ↦ ∑ i ∈ s', F i G' U') G U = ∑ i ∈ s', ΦCh a b hb (F i) G U := by
  classical induction s' using Finset.induction_on with
  | empty => simpa using phiChain_const x y p q mVec β s t a b hb 0 G U
  | @insert i₀ s' hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]; rw [phiChain_add x y p q mVec β s t a b hb
      (hF i₀ (Finset.mem_insert_self i₀ s')) (HasTailExpBound.finset_sum s' fun i hi ↦
        hF i (Finset.mem_insert_of_mem hi)), ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]
lemma phiChain_nonneg (a b : ℕ) (hb : b ≤ r) {F} (hF : ∀ G' U', 0 ≤ F G' U') (G U) :
    0 ≤ ΦCh a b hb F G U :=
  ch_pres (fun H ↦ ∀ G' U', 0 ≤ H G' U') Φ0 Φs (fun _ hk _ ↦ phiOp_nonneg x y p q mVec β s t hk)
    a b hb hF G U
lemma phiChain_mono (a b : ℕ) (hb : b ≤ r) {F₁ F₂}
    (h₁ : HasTailExpBound 0 F₁) (h₂ : HasTailExpBound 0 F₂) (hle : ∀ G' U', F₁ G' U' ≤ F₂ G' U')
    (G U) : ΦCh a b hb F₁ G U ≤ ΦCh a b hb F₂ G U := by
  have h0 := phiChain_nonneg x y p q mVec β s t a b hb
    (F := fun G' U' ↦ F₂ G' U' - F₁ G' U') (fun G' U' ↦ sub_nonneg.mpr (hle G' U')) G U
  rw [phiChain_sub x y p q mVec β s t a b hb h₂ h₁] at h0; linarith
lemma abs_phiChain_le_of_abs_le (a b : ℕ) (hb : b ≤ r) {F} {M : ℝ}
    (hbF : ∀ G' U', |F G' U'| ≤ M) (G U) : |ΦCh a b hb F G U| ≤ M :=
  ch_pres (fun H ↦ ∀ G' U', |H G' U'| ≤ M) Φ0 Φs
    (fun _ hk _ ↦ abs_phiOp_le_of_abs_le x y p q mVec β s t hk) a b hb hbF G U
end NonemptyPhiAndRaw
end PhiOpAndChain

/-! ### 4. Joint product Gaussian law across all levels and Fubini collapse -/

/-- Joint product Gaussian measure across all $r + 1$ auxiliary levels. -/
noncomputable def allLevelsMeasure (m n : ℕ) {r : ℕ} (p q : Fin (r + 2) → ℝ) :
    Measure (Lev m n r) := Measure.pi (levelMeasure m n p q)
lemma allLevelsMeasure_def (m n : ℕ) {r : ℕ} (p q : Fin (r + 2) → ℝ) :
    allLevelsMeasure m n p q = Measure.pi (levelMeasure m n p q) := rfl
instance instIsProbabilityMeasureAllLevelsMeasure (m n : ℕ) {r : ℕ} (p q : Fin (r + 2) → ℝ) :
    IsProbabilityMeasure (allLevelsMeasure m n p q) := by rw [allLevelsMeasure_def]; infer_instance

/-- Full joint Gaussian measure across $(G, \mathcal{U}_1, \dots, \mathcal{U}_{r+1})$. -/
noncomputable def fullGaussianMeasure (m n : ℕ) {r : ℕ} (p q : Fin (r + 2) → ℝ) :
    Measure (Mat m n × (Lev m n r)) := (matrixStdGaussian m n).prod (allLevelsMeasure m n p q)
lemma fullGaussianMeasure_def (m n : ℕ) {r : ℕ} (p q : Fin (r + 2) → ℝ) :
    fullGaussianMeasure m n p q = (matrixStdGaussian m n).prod (allLevelsMeasure m n p q) := rfl
instance instIsProbabilityMeasureFullGaussianMeasure (m n : ℕ) {r : ℕ} (p q : Fin (r + 2) → ℝ) :
    IsProbabilityMeasure (fullGaussianMeasure m n p q) := by
  rw [fullGaussianMeasure_def]; infer_instance

lemma integrable_exp_tailL1Norm_full {m n r : ℕ} (p q : Fin (r + 2) → ℝ) (k : ℕ) (B : ℝ) :
    Integrable (fun ω : Mat m n × (Lev m n r) ↦ Real.exp (B * tailL1Norm k ω.1 ω.2))
      (fullGaussianMeasure m n p q) := by
  rw [fullGaussianMeasure_def, allLevelsMeasure_def]
  refine (Integrable.mul_prod (integrable_exp_matrixL1Norm m n |B|)
    (Integrable.fintype_prod fun c ↦ integrable_exp_levelL1Norm p q c |B|)).mono'
    (Real.continuous_exp.comp (continuous_const.mul (continuous_tailL1Norm k))
      |>.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum, ← Finset.mul_sum,
    ← Real.exp_add, ← mul_add, ← tailL1Norm_zero]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_of_nonneg (tailL1Norm_nonneg k ω.1 ω.2)]
  exact mul_le_mul_of_nonneg_left (tailL1Norm_antitone (Nat.zero_le k) ω.1 ω.2) (abs_nonneg B)

lemma HasTailExpBound.integrable_allLevels {m n r k : ℕ} (p q : Fin (r + 2) → ℝ) {F : CFn m n r}
    (hF : HasTailExpBound k F) (G : Mat m n) :
    Integrable (fun U ↦ F G U) (allLevelsMeasure m n p q) := by
  rw [allLevelsMeasure_def]; obtain ⟨hc, K, B, hK, hB, hb⟩ := hF
  refine ((Integrable.fintype_prod fun c ↦ integrable_exp_levelL1Norm p q c B).const_mul
    (K * Real.exp (B * matrixL1Norm G))).mono'
    (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable (ae_of_all _ fun U ↦ ?_)
  rw [Real.norm_eq_abs]; exact (hb G U).trans <| (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (tailL1Norm_antitone (Nat.zero_le k) G U) hB)) hK).trans_eq
    (by rw [tailL1Norm_zero, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum, mul_assoc])

lemma HasTailExpBound.integrable_full {m n r k : ℕ} (p q : Fin (r + 2) → ℝ) {F : CFn m n r}
    (hF : HasTailExpBound k F) : Integrable (fun ω ↦ F ω.1 ω.2) (fullGaussianMeasure m n p q) := by
  obtain ⟨hc, K, B, _, _, hb⟩ := hF
  exact ((integrable_exp_tailL1Norm_full p q k B).const_mul K).mono' hc.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω.1 ω.2)

/-- An `r`-level-invariant functional with `HasTailExpBound 0` has the same expectation under
`expectOuter` and `fullGaussianMeasure`. -/
theorem expectOuter_eq_integral_full_of_isLevelInvariant {m n r : ℕ} (p q : Fin (r + 2) → ℝ)
    {F : CFn m n r} (hI : IsLevelInvariant r F) (hB : HasTailExpBound 0 F) :
    expectOuter p q F = ∫ ω, F ω.1 ω.2 ∂fullGaussianMeasure m n p q := by
  rw [expectOuter_def, fullGaussianMeasure_def, integral_prod _ (hB.integrable_outer p q),
    integral_prod _ (hB.integrable_full p q)]
  refine integral_congr_ae (ae_of_all _ fun G ↦ ?_); dsimp only
  rw [allLevelsMeasure_def, ← TauCeti.integral_integral_update_pi (levelMeasure m n p q)
    (Fin.last r) (by simpa [allLevelsMeasure_def] using hB.integrable_allLevels p q G)]
  have hconst (U : Lev m n r) :
      (∫ ur, F G (Function.update U (Fin.last r) ur) ∂levelMeasure m n p q (Fin.last r)) =
        ∫ ur, F G (Function.update 0 (Fin.last r) ur) ∂levelMeasure m n p q (Fin.last r) :=
    integral_congr_ae (ae_of_all _ fun ur ↦ by
      dsimp only
      rw [hI.eq_update_last G (Function.update U (Fin.last r) ur), Function.update_self])
  simp_rw [hconst]; rw [integral_const, probReal_univ, one_smul]

private lemma prod_ratio_div_zero : ∀ (m' : ℕ) (g : ℕ → ℝ), (∀ k < m', g k ≠ 0) →
    (∏ v : Fin m', g v.1 / g (v.1 + 1)) / g 0 = (g m')⁻¹
  | 0, _, _ => by simp
  | m' + 1, g, hg => by
    rw [Fin.prod_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_div_right_comm, prod_ratio_div_zero m' g fun k hk ↦ hg k (Nat.lt_succ_of_lt hk),
      ← mul_div_assoc, inv_mul_cancel₀ (hg m' (Nat.lt_succ_self m')), one_div]

section FullCollapse
variable {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂] {n m r : ℕ}
  (x : I₁ → EuclideanSpace ℝ (Fin n)) (y : I₂ → EuclideanSpace ℝ (Fin m))
  (p q mVec : Fin (r + 2) → ℝ) (β s t : ℝ)

local notation "ζC" => zetaCascade x y p q mVec β s t
local notation "ΦOp" => Papers.arxiv_2311_18092.phiOp x y p q mVec β s t
local notation "ΦCh" => Papers.arxiv_2311_18092.phiChain x y p q mVec β s t
local notation "RCh" => Papers.arxiv_2311_18092.rawChain x y p q mVec β s t

/-- Partial Radon-Nikodym cascade product $\prod_{v=c+1}^r (\zeta_{v-1}^{m_v / m_{v-1}} / \zeta_v)$
from level `c` up to `r`. -/
noncomputable def cascadeWeightFrom (c : ℕ) (G : Mat m n) (U : Lev m n r) : ℝ :=
  ∏ v : Fin r, if c ≤ v.1 then
    (ζC v.1 v.2.le G U) ^ (mVec v.castSucc.succ / mVec v.castSucc.castSucc) / ζC (v.1 + 1) v.2 G U
  else 1
lemma cascadeWeightFrom_def (c : ℕ) (G U) :
    cascadeWeightFrom x y p q mVec β s t c G U = ∏ v : Fin r, if c ≤ v.1 then
      (ζC v.1 v.2.le G U) ^ (mVec v.castSucc.succ / mVec v.castSucc.castSucc) /
        ζC (v.1 + 1) v.2 G U else 1 := rfl

/-- Full Radon-Nikodym cascade weight $\prod_{v=1}^r (\zeta_{v-1}^{m_v / m_{v-1}} / \zeta_v)$. -/
noncomputable def cascadeWeight (G : Mat m n) (U : Lev m n r) : ℝ :=
  ∏ v : Fin r, (ζC v.1 v.2.le G U) ^ (mVec v.castSucc.succ / mVec v.castSucc.castSucc) /
    ζC (v.1 + 1) v.2 G U
lemma cascadeWeight_def (G U) :
    cascadeWeight x y p q mVec β s t G U =
      ∏ v : Fin r, (ζC v.1 v.2.le G U) ^ (mVec v.castSucc.succ / mVec v.castSucc.castSucc) /
        ζC (v.1 + 1) v.2 G U := rfl

local notation "CWFrom" => Papers.arxiv_2311_18092.cascadeWeightFrom x y p q mVec β s t
local notation "CW" => Papers.arxiv_2311_18092.cascadeWeight x y p q mVec β s t

@[simp] lemma cascadeWeightFrom_zero (G U) : CWFrom 0 G U = CW G U := by
  simp [cascadeWeightFrom_def, cascadeWeight_def]
lemma cascadeWeightFrom_of_ge {c : ℕ} (hrc : r ≤ c) (G U) : CWFrom c G U = 1 := by
  rw [cascadeWeightFrom_def]; exact Finset.prod_eq_one fun v _ ↦ by simp [show ¬ c ≤ v.1 by omega]
lemma cascadeWeightFrom_step {c : ℕ} (hc : c < r) (G U) :
    let idx : Fin (r + 1) := ⟨c, Nat.lt_succ_of_lt hc⟩
    CWFrom c G U = CWFrom (c + 1) G U *
      ((ζC c hc.le G U) ^ (mVec idx.succ / mVec idx.castSucc) / ζC (c + 1) hc G U) := by
  dsimp only; rw [cascadeWeightFrom_def, cascadeWeightFrom_def]; let vc : Fin r := ⟨c, hc⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ vc),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ vc)]
  simp only [vc, le_rfl, Nat.not_le.mpr (Nat.lt_succ_self c), ↓reduceIte, mul_one]
  congr 1; refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hne : v.1 ≠ c := fun h ↦ Finset.ne_of_mem_erase hv (Fin.ext h)
  simp only [show (c ≤ v.1) = (c + 1 ≤ v.1) from propext (by omega)]
lemma isLevelInvariant_cascadeWeightFrom (c : ℕ) : IsLevelInvariant c (CWFrom c) := by
  refine IsLevelInvariant.finset_prod Finset.univ fun v _ ↦ ?_
  by_cases hcv : c ≤ v.1 <;> simp only [hcv, ↓reduceIte]
  · exact (((isLevelInvariant_zetaCascade x y p q mVec β s t v.2.le).rpow_const _).div
      ((isLevelInvariant_zetaCascade x y p q mVec β s t v.2).mono (Nat.le_succ _))).mono hcv
  · exact IsLevelInvariant.const c 1

section NonemptyCollapse
variable [Nonempty I₁] [Nonempty I₂]

lemma hasTailExpBound_cascadeWeightFrom (c : ℕ) : HasTailExpBound c (CWFrom c) := by
  refine HasTailExpBound.finset_prod Finset.univ fun v _ ↦ ?_
  by_cases hcv : c ≤ v.1 <;> simp only [hcv, ↓reduceIte]
  · exact (hasTailExpBound_phiOp_weight x y p q mVec β s t v.2).mono hcv
  · exact HasTailExpBound.const c 1
lemma hasTailExpBound_cascadeWeight : HasTailExpBound 0 CW := by
  convert hasTailExpBound_cascadeWeightFrom x y p q mVec β s t 0 using 1
  ext G U; exact (cascadeWeightFrom_zero x y p q mVec β s t G U).symm

/-- Single-step Fubini identity collapsing `phiOp` against a `(k + 1)`-level-invariant multiplier
under `fullGaussianMeasure`. -/
theorem integral_full_phiOp_mul {k : ℕ} (hk : k < r) {M F}
    (hMI : IsLevelInvariant (k + 1) M) (hMB : HasTailExpBound 0 M) (hFB : HasTailExpBound 0 F) :
    let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
    ∫ ω, M ω.1 ω.2 * ΦOp k hk F ω.1 ω.2 ∂fullGaussianMeasure m n p q =
      ∫ ω, M ω.1 ω.2 *
        ((ζC k hk.le ω.1 ω.2) ^ (mVec idx.succ / mVec idx.castSucc) / ζC (k + 1) hk ω.1 ω.2) *
        F ω.1 ω.2 ∂fullGaussianMeasure m n p q := by
  dsimp only; let idx : Fin (r + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
  have hL := hMB.mul (hFB.phiOp_zero x y p q mVec β s t hk)
  have hR := (hMB.mul ((hasTailExpBound_phiOp_weight x y p q mVec β s t hk).mono
    (Nat.zero_le k))).mul hFB
  rw [fullGaussianMeasure_def, integral_prod _ (hL.integrable_full p q),
    integral_prod _ (hR.integrable_full p q)]
  refine integral_congr_ae (ae_of_all _ fun G ↦ ?_); dsimp only; symm
  rw [allLevelsMeasure_def, ← TauCeti.integral_integral_update_pi (levelMeasure m n p q) idx
    (by simpa [allLevelsMeasure_def] using hR.integrable_allLevels p q G)]
  refine integral_congr_ae (ae_of_all _ fun U ↦ ?_); dsimp only
  rw [phiOp_def, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun uk ↦ ?_)
  dsimp only; rw [hMI idx (Nat.lt_succ_self k) G U uk,
    zetaCascade_update_of_lt x y p q mVec β s t hk (Nat.lt_succ_self k) G U uk, mul_assoc]

/-- Fubini collapse of `expectOuter (phiChain ... c r le_rfl F)` for any `c`-level-invariant
functional `F` with `HasTailExpBound 0`. -/
theorem expectOuter_phiChain_eq_integral_full {c : ℕ} (hc : c ≤ r)
    {F} (hFI : IsLevelInvariant c F) (hFB : HasTailExpBound 0 F) :
    expectOuter p q (ΦCh c r le_rfl F) =
      ∫ ω, CWFrom c ω.1 ω.2 * F ω.1 ω.2 ∂fullGaussianMeasure m n p q := by
  induction hd : r - c generalizing c F with
  | zero =>
    obtain rfl : c = r := by omega
    rw [phiChain_self, expectOuter_eq_integral_full_of_isLevelInvariant p q hFI hFB]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only; rw [cascadeWeightFrom_of_ge x y p q mVec β s t le_rfl, one_mul])
  | succ d ih =>
    have hlt : c < r := by omega
    rw [phiChain_step_low x y p q mVec β s t hlt le_rfl hlt F,
      ih hlt (isLevelInvariant_phiOp x y p q mVec β s t hlt hFI)
        (hFB.phiOp_zero x y p q mVec β s t hlt) (by omega),
      integral_full_phiOp_mul x y p q mVec β s t hlt
        (isLevelInvariant_cascadeWeightFrom x y p q mVec β s t (c + 1))
        ((hasTailExpBound_cascadeWeightFrom x y p q mVec β s t (c + 1)).mono (Nat.zero_le _)) hFB]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only; rw [← cascadeWeightFrom_step x y p q mVec β s t hlt])

/-- Full Fubini collapse of `expectOuter (phiChain ... 0 r le_rfl F)` for any `HasTailExpBound 0`
functional `F`. -/
theorem expectOuter_phiChain_zero_eq_integral_full {F} (hFB : HasTailExpBound 0 F) :
    expectOuter p q (ΦCh 0 r le_rfl F) =
      ∫ ω, CW ω.1 ω.2 * F ω.1 ω.2 ∂fullGaussianMeasure m n p q := by
  simpa only [cascadeWeightFrom_zero] using
    expectOuter_phiChain_eq_integral_full x y p q mVec β s t (Nat.zero_le r)
      (isLevelInvariant_zero F) hFB

/-- Full-product Fubini collapse for `rawChain ... 0 r le_rfl F / zetaCascade ... r`. -/
theorem expectOuter_rawChain_div_eq_integral_full {F} (hFB : HasTailExpBound 0 F) :
    expectOuter p q (fun G U ↦ RCh 0 r le_rfl F G U / ζC r le_rfl G U) =
      ∫ ω, (ζC r le_rfl ω.1 ω.2)⁻¹ *
        (∏ v : Fin r, (ζC v.1 (Nat.le_of_lt v.2) ω.1 ω.2) ^
          (mVec v.castSucc.succ / mVec v.castSucc.castSucc - 1)) *
        F ω.1 ω.2 ∂fullGaussianMeasure m n p q := by
  have hdiv : (fun G U ↦ RCh 0 r le_rfl F G U / ζC r le_rfl G U) =
      ΦCh 0 r le_rfl (fun G' U' ↦ F G' U' / ζC 0 (Nat.zero_le r) G' U') := by
    ext G U; exact rawChain_div_zetaCascade x y p q mVec β s t (Nat.zero_le r) le_rfl F G U
  have hF0 : HasTailExpBound 0 (fun G' U' ↦ F G' U' / ζC 0 (Nat.zero_le r) G' U') := by
    convert hFB.mul (hasTailExpBound_zetaCascade_rpow x y p q mVec β s t 0 (Nat.zero_le r) (-1))
      using 1; ext; rw [div_eq_mul_inv, Real.rpow_neg_one]
  rw [hdiv, expectOuter_phiChain_zero_eq_integral_full x y p q mVec β s t hF0]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only
  let g : ℕ → ℝ := fun k ↦ if hk : k ≤ r then ζC k hk ω.1 ω.2 else 1
  let P : ℝ := ∏ v : Fin r, (ζC v.1 (Nat.le_of_lt v.2) ω.1 ω.2) ^
    (mVec v.castSucc.succ / mVec v.castSucc.castSucc - 1)
  have hg_eq (k : ℕ) (hk : k ≤ r) : ζC k hk ω.1 ω.2 = g k := by simp [g, hk]
  have hg_ne (k : ℕ) (hk : k < r) : g k ≠ 0 := by
    rw [← hg_eq k hk.le]; exact (zetaCascade_pos x y p q mVec β s t k hk.le ω.1 ω.2).ne'
  have hcw : CW ω.1 ω.2 = P * ∏ v : Fin r, (g v.1 / g (v.1 + 1)) := by
    rw [cascadeWeight_def, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [Real.rpow_sub_one (zetaCascade_pos x y p q mVec β s t v.1 v.2.le ω.1 ω.2).ne',
      hg_eq v.1 v.2.le, hg_eq (v.1 + 1) v.2]
    have hv := hg_ne v.1 v.2; field_simp
  rw [hcw, hg_eq 0 (Nat.zero_le r), hg_eq r le_rfl]
  calc (P * ∏ v : Fin r, (g v.1 / g (v.1 + 1))) * (F ω.1 ω.2 / g 0)
      = ((∏ v : Fin r, (g v.1 / g (v.1 + 1))) / g 0) * P * F ω.1 ω.2 := by ring
    _ = (g r)⁻¹ * P * F ω.1 ω.2 := by rw [prod_ratio_div_zero r g hg_ne]
end NonemptyCollapse
end FullCollapse

end Papers.arxiv_2311_18092
