module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Barcelo, Alexander Kozachinskiy,
   Anthony Widjaja Lin, Vladimir Podolskii, "Logical Languages Accepted by Transformer Encoders
   with Hard Attention", arXiv:2310.03817, https://arxiv.org/abs/2310.03817. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03817.Defs
public import Papers.arxiv_2310_03817.TransformerCombinators
public import Papers.arxiv_2310_03817.UHATExpressivity

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AHAT Combinators, Base Encoding, and Counting-Term Construction

This module builds the foundational Average Hard Attention Transformer (`AHAT`) gadgets needed for
Theorem 2 (`LTL(C, +) ⊆ AHAT`, `main.tex:592-597`, `main.tex:704-761`):

1. State-threading AHAT combinators (`keepBaseCoord`, `applyGadgetAHAT`, `runSubAHAT`,
   `getLastValAHAT`, `linearCombAHAT`).
2. The base token + positional encoding (`ahatTokenEmb`, `ahatPosEnc`, `ahatBaseSeq`) storing
   `(i, 1/(i+1), (-1)^i, cos α_i, sin α_i, i^2)`, one-hot letters, and `(θ_n(i), θ_n(n))`.
3. Strict-maximum AHAT layers for `X` (`nextShiftLayerAHAT`) and `U` (`untilAttnLayerAHAT`).
4. The counting-term AHAT (`countBothAHAT`) computing `←#φ` and `→#φ` via future-masked uniform
   averaging (`prefixAvgLayerAHAT`), quadratic recovery (`recoverDLayerAHAT`), and last-position
   broadcast (`getLastValAHAT`).

All declarations live inside `namespace Papers.arxiv_2310_03817` and are proved unconditionally
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2310_03817

/-! ### 1. State-Threading AHAT Combinators -/

/-- Extract coordinate equality from an `eTake` equality. -/
theorem eTake_coord {d r : ℕ} {u : EuclideanSpace ℝ (Fin (d + r))}
    {w : EuclideanSpace ℝ (Fin d)} (h : eTake (d := d) (r := r) u = w) (k : ℕ) (hk : k < d) :
    u ⟨k, by omega⟩ = w ⟨k, hk⟩ := by
  have hk' := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ (x : Fin d → ℝ)) h) ⟨k, hk⟩
  simpa [eTake_apply] using hk'

/-- Keep the first `d₀` coordinates and select coordinate `outIdx` as coordinate `d₀`. -/
noncomputable def keepBaseCoord (d₀ k : ℕ) (outIdx : Fin (d₀ + k)) :
    EuclideanSpace ℝ (Fin (d₀ + k)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
  selectAffine fun i : Fin (d₀ + 1) ↦ if h : i.val < d₀ then ⟨i.val, by omega⟩ else outIdx

/-- Coordinate specification of `keepBaseCoord`. -/
theorem keepBaseCoord_spec {d₀ k : ℕ} (outIdx : Fin (d₀ + k))
    (v : EuclideanSpace ℝ (Fin (d₀ + k))) :
    eTake (d := d₀) (r := 1) (keepBaseCoord d₀ k outIdx v) = eTake (d := d₀) (r := k) v ∧
    keepBaseCoord d₀ k outIdx v ⟨d₀, Nat.lt_succ_self d₀⟩ = v outIdx := by
  constructor
  · apply eVec_ext
    intro a
    simp only [keepBaseCoord, eTake_apply, selectAffine_apply, Fin.val_castAdd, a.isLt,
      ↓reduceDIte]
    rfl
  · simp [keepBaseCoord]

/-- Apply a `k`-input, `1`-output AHAT gadget `G` to selected coordinates `sel : Fin k → Fin d`,
preserving all `d` existing coordinates and appending the output at coordinate `d`. -/
noncomputable def applyGadgetAHAT {d k : ℕ} (sel : Fin k → Fin d) (G : AHAT k 1) :
    AHAT d (d + 1) :=
  let prep : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (k + d)) :=
    selectAffine (Fin.addCases sel id)
  let post : EuclideanSpace ℝ (Fin (1 + d)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    selectAffine (Fin.addCases (fun i : Fin d ↦ Fin.natAdd 1 i) (fun j : Fin 1 ↦ Fin.castAdd d j))
  (AHAT.ofAffine prep).comp ((G.extendRight d).comp (AHAT.ofAffine post))

/-- Evaluation specification of `applyGadgetAHAT`. -/
theorem eval_applyGadgetAHAT {d k n : ℕ} (sel : Fin k → Fin d) (G : AHAT k 1)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    eTake (d := d) (r := 1) ((applyGadgetAHAT sel G).eval v i) = v i ∧
    (applyGadgetAHAT sel G).eval v i ⟨d, Nat.lt_succ_self d⟩ =
      G.eval (fun r ↦ eVec fun s ↦ v r (sel s)) i 0 := by
  let prep : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (k + d)) :=
    selectAffine (Fin.addCases sel id)
  have hprep : (AHAT.ofAffine prep).eval v =
      fun r ↦ eAppend (eVec fun s ↦ v r (sel s)) (v r) := by
    funext r
    apply eVec_ext
    intro m
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) m <;> simp [prep]
  have hext := AHAT.eval_extendRight d G (fun j ↦ eVec fun r ↦ v j (sel r)) v
  have hcoord : ∀ j : Fin (d + 1),
      (applyGadgetAHAT sel G).eval v i j =
        Fin.addCases (fun a : Fin d ↦ v i a)
          (fun b : Fin 1 ↦ G.eval (fun r ↦ eVec fun s ↦ v r (sel s)) i b) j := by
    intro j
    simp only [applyGadgetAHAT, AHAT.eval_comp]
    rw [hprep, hext]
    simp only [AHAT.eval_ofAffine, selectAffine_apply]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j <;> simp
  constructor
  · apply eVec_ext
    intro a
    rw [eTake_apply, hcoord (Fin.castAdd 1 a)]
    simp
  · have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.natAdd d (0 : Fin 1) := by
      ext; simp
    rw [hlast, hcoord (Fin.natAdd d 0)]
    simp

/-- Run a base-preserving AHAT `T : AHAT d₀ (d₀ + 1)` on the first `d₀` coordinates of `ℝ^(d₀ + r)`
while keeping all `r` extra coordinates intact and appending the new output at index `d₀ + r`. -/
noncomputable def runSubAHAT {d₀ r : ℕ} (T : AHAT d₀ (d₀ + 1)) :
    AHAT (d₀ + r) (d₀ + r + 1) :=
  let perm : EuclideanSpace ℝ (Fin (d₀ + 1 + r)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + r + 1)) :=
    selectAffine fun k ↦
      if h : k.val < d₀ then ⟨k.val, by omega⟩
      else if h2 : k.val < d₀ + r then ⟨k.val + 1, by omega⟩
      else ⟨d₀, by omega⟩
  (T.extendRight r).comp (AHAT.ofAffine perm)

/-- Evaluation specification of `runSubAHAT`. -/
theorem eval_runSubAHAT {d₀ r n : ℕ} (T : AHAT d₀ (d₀ + 1))
    (x : Fin n → EuclideanSpace ℝ (Fin d₀)) (y : Fin n → EuclideanSpace ℝ (Fin r))
    (hpres : ∀ j, eTake (d := d₀) (r := 1) (T.eval x j) = x j) (i : Fin n) :
    eTake (d := d₀ + r) (r := 1) ((runSubAHAT T).eval (fun j ↦ eAppend (x j) (y j)) i) =
      eAppend (x i) (y i) ∧
    (runSubAHAT T).eval (fun j ↦ eAppend (x j) (y j)) i ⟨d₀ + r, Nat.lt_succ_self _⟩ =
      T.eval x i ⟨d₀, Nat.lt_succ_self _⟩ := by
  have hext := AHAT.eval_extendRight r T x y
  constructor
  · apply eVec_ext
    intro m
    simp only [runSubAHAT, AHAT.eval_comp, hext, AHAT.eval_ofAffine, eTake_apply,
      selectAffine_apply]
    have hlt : m.val < d₀ + r := m.isLt
    by_cases h1 : m.val < d₀
    · simp only [Fin.val_castAdd, h1, ↓reduceDIte]
      have hcast : (⟨m.val, by omega⟩ : Fin (d₀ + 1 + r)) =
          Fin.castAdd r (Fin.castAdd 1 ⟨m.val, h1⟩) := by ext; simp
      rw [hcast, eAppend_castAdd]
      have hleft : eAppend (x i) (y i) m = x i ⟨m.val, h1⟩ := by
        have hm : m = Fin.castAdd r ⟨m.val, h1⟩ := by ext; simp
        conv_lhs => rw [hm]
        rw [eAppend_castAdd]
      rw [hleft]
      exact eTake_coord (hpres i) m.val h1
    · simp only [Fin.val_castAdd, h1, hlt, ↓reduceDIte]
      have hcast : (⟨m.val + 1, by omega⟩ : Fin (d₀ + 1 + r)) =
          Fin.natAdd (d₀ + 1) ⟨m.val - d₀, by omega⟩ := by ext; dsimp; omega
      rw [hcast, eAppend_natAdd]
      have hm : m = Fin.natAdd d₀ ⟨m.val - d₀, by omega⟩ := by ext; dsimp; omega
      conv_rhs => rw [hm]
      rw [eAppend_natAdd]
  · simp only [runSubAHAT, AHAT.eval_comp, hext, AHAT.eval_ofAffine, selectAffine_apply]
    have hnot1 : ¬ d₀ + r < d₀ := by omega
    have hnot2 : ¬ d₀ + r < d₀ + r := lt_irrefl _
    simp only [hnot1, hnot2, ↓reduceDIte]
    have hcast : (⟨d₀, by omega⟩ : Fin (d₀ + 1 + r)) =
        Fin.castAdd r ⟨d₀, Nat.lt_succ_self d₀⟩ := by ext; simp
    rw [hcast, eAppend_castAdd]

/-- `3 → 1` AHAT broadcasting the last-position value of coordinate `0` (given coordinate `2` holds
`1 / (i + 1)`). -/
noncomputable def getLastValAHAT : AHAT 3 1 :=
  .cons broadcastLastLayerAHAT (AHAT.ofAffine (selectAffine fun _ : Fin 1 ↦ (3 : Fin 4)))

/-- Evaluation specification of `getLastValAHAT`. -/
theorem eval_getLastValAHAT {n : ℕ} (hn : 0 < n) (v : Fin n → EuclideanSpace ℝ (Fin 3))
    (hinv : ∀ j : Fin n, v j 2 = 1 / ((j.val : ℝ) + 1)) (i : Fin n) :
    getLastValAHAT.eval v i 0 = v ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 0 := by
  simp only [getLastValAHAT, AHAT.eval_cons, AHAT.eval_ofAffine, selectAffine_apply,
    eval_broadcastLastLayerAHAT hn v hinv i]
  simp

/-- Linear-combination AHAT: given weights `w : Fin k → ℝ` and base-preserving AHATs
`Ts : Fin k → AHAT d₀ (d₀ + 1)`, preserves coordinates `< d₀` and outputs
`∑ r : Fin k, w r * (Ts r).eval x i d₀` at coordinate `d₀`. -/
noncomputable def linearCombAHAT {d₀ : ℕ} :
    {k : ℕ} → (Fin k → ℝ) → (Fin k → AHAT d₀ (d₀ + 1)) → AHAT d₀ (d₀ + 1)
  | 0, _, _ =>
      AHAT.ofAffine (mkAffineMap
        (fun j k : Fin _ ↦ if j.val < d₀ then (if k.val = j.val then 1 else 0) else 0)
        (fun _ ↦ 0))
  | k + 1, w, Ts =>
      let prev : AHAT d₀ (d₀ + 1) :=
        linearCombAHAT (fun r : Fin k ↦ w r.castSucc) (fun r : Fin k ↦ Ts r.castSucc)
      let addStep : EuclideanSpace ℝ (Fin (d₀ + 1 + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
        mkAffineMap
          (fun j m ↦
            if j.val < d₀ then (if m.val = j.val then 1 else 0)
            else if m.val = d₀ then 1
            else if m.val = d₀ + 1 then w (Fin.last k)
            else 0)
          (fun _ ↦ 0)
      prev.comp ((runSubAHAT (r := 1) (Ts (Fin.last k))).comp (AHAT.ofAffine addStep))

/-- Evaluation specification of `linearCombAHAT`. -/
theorem eval_linearCombAHAT {d₀ n : ℕ} :
    ∀ {k : ℕ} (w : Fin k → ℝ) (Ts : Fin k → AHAT d₀ (d₀ + 1))
      (x : Fin n → EuclideanSpace ℝ (Fin d₀)),
      (∀ r j, eTake (d := d₀) (r := 1) ((Ts r).eval x j) = x j) →
      ∀ i : Fin n,
        eTake (d := d₀) (r := 1) ((linearCombAHAT w Ts).eval x i) = x i ∧
        (linearCombAHAT w Ts).eval x i ⟨d₀, Nat.lt_succ_self d₀⟩ =
          ∑ r : Fin k, w r * (Ts r).eval x i ⟨d₀, Nat.lt_succ_self d₀⟩ := by
  intro k
  induction k with
  | zero =>
    intro w Ts x _ i
    constructor
    · apply eVec_ext
      intro a
      simp only [linearCombAHAT, AHAT.eval_ofAffine, eTake_apply, mkAffineMap_apply,
        Fin.val_castAdd, a.isLt, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        have hne : b.val ≠ a.val := fun h ↦ hba (Fin.ext h)
        simp [hne]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · simp only [linearCombAHAT, AHAT.eval_ofAffine, mkAffineMap_apply, lt_irrefl, ↓reduceIte,
        zero_mul, Finset.sum_const_zero, add_zero, Finset.univ_eq_empty, Finset.sum_empty]
  | succ k ih =>
    intro w Ts x hpres i
    let prev := linearCombAHAT (fun r : Fin k ↦ w r.castSucc) (fun r : Fin k ↦ Ts r.castSucc)
    have hprev : ∀ j : Fin n, eTake (d := d₀) (r := 1) (prev.eval x j) = x j ∧
        prev.eval x j ⟨d₀, Nat.lt_succ_self d₀⟩ =
          ∑ r : Fin k, w r.castSucc * (Ts r.castSucc).eval x j ⟨d₀, Nat.lt_succ_self d₀⟩ :=
      fun j ↦ ih _ _ x (fun r ↦ hpres r.castSucc) j
    have heq_app : prev.eval x =
        fun j ↦ eAppend (x j) (eVec fun _ : Fin 1 ↦ prev.eval x j ⟨d₀, Nat.lt_succ_self d₀⟩) := by
      funext j
      apply eVec_ext
      intro m
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) m
      · rw [eAppend_castAdd]
        exact eTake_coord (hprev j).1 a.val a.isLt
      · fin_cases b
        rw [eAppend_natAdd]
        simp only [eVec_apply]
        exact congrArg (prev.eval x j) (by ext; simp)
    have hrun := eval_runSubAHAT (r := 1) (Ts (Fin.last k)) x
      (fun j ↦ eVec fun _ : Fin 1 ↦ prev.eval x j ⟨d₀, Nat.lt_succ_self d₀⟩)
      (hpres (Fin.last k)) i
    have hrun_coord : ∀ m : Fin (d₀ + 1 + 1),
        (runSubAHAT (r := 1) (Ts (Fin.last k))).eval (prev.eval x) i m =
          if h1 : m.val < d₀ then x i ⟨m.val, h1⟩
          else if m.val = d₀ then prev.eval x i ⟨d₀, Nat.lt_succ_self d₀⟩
          else (Ts (Fin.last k)).eval x i ⟨d₀, Nat.lt_succ_self d₀⟩ := by
      intro m
      conv_lhs => rw [heq_app]
      by_cases h1 : m.val < d₀
      · simp only [h1, ↓reduceDIte]
        have hm := eTake_coord hrun.1 m.val (by omega)
        have hcast : (⟨m.val, by omega⟩ : Fin (d₀ + 1)) = Fin.castAdd 1 ⟨m.val, h1⟩ := by ext; simp
        rw [hcast, eAppend_castAdd] at hm
        exact hm
      · simp only [h1, ↓reduceDIte]
        by_cases h2 : m.val = d₀
        · simp only [h2, ↓reduceIte]
          have hm := eTake_coord hrun.1 m.val (by omega)
          have hcast : (⟨m.val, by omega⟩ : Fin (d₀ + 1)) = Fin.natAdd d₀ (0 : Fin 1) := by
            ext; simp [h2]
          rw [hcast, eAppend_natAdd, eVec_apply] at hm
          exact hm
        · simp only [h2, ↓reduceIte]
          have hm : m = ⟨d₀ + 1, Nat.lt_succ_self _⟩ := by
            apply Fin.ext; dsimp only; have := m.isLt; omega
          rw [hm]
          exact hrun.2
    constructor
    · apply eVec_ext
      intro a
      simp only [linearCombAHAT, AHAT.eval_comp, AHAT.eval_ofAffine, eTake_apply,
        mkAffineMap_apply, Fin.val_castAdd, a.isLt, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single (⟨a.val, by omega⟩ : Fin (d₀ + 1 + 1))]
      · simp only [↓reduceIte, one_mul]
        change (runSubAHAT (r := 1) (Ts (Fin.last k))).eval (prev.eval x) i ⟨a.val, by omega⟩ = _
        rw [hrun_coord]
        simp [a.isLt]
      · intro b _ hba
        have hne : b.val ≠ a.val := fun h ↦ hba (Fin.ext h)
        simp [hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    · simp only [linearCombAHAT, AHAT.eval_comp, AHAT.eval_ofAffine, mkAffineMap_apply,
        lt_irrefl, ↓reduceIte, add_zero]
      let i1 : Fin (d₀ + 1 + 1) := ⟨d₀, by omega⟩
      let i2 : Fin (d₀ + 1 + 1) := ⟨d₀ + 1, by omega⟩
      have hne : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      have hsum : (∑ m : Fin (d₀ + 1 + 1),
          (if m.val = d₀ then (1 : ℝ) else if m.val = d₀ + 1 then w (Fin.last k) else 0) *
            (runSubAHAT (r := 1) (Ts (Fin.last k))).eval (prev.eval x) i m) =
          1 * (runSubAHAT (r := 1) (Ts (Fin.last k))).eval (prev.eval x) i i1 +
          w (Fin.last k) * (runSubAHAT (r := 1) (Ts (Fin.last k))).eval (prev.eval x) i i2 := by
        rw [← Finset.sum_subset (s₁ := {i1, i2}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne]
          simp [i1, i2]
        · intro m _ hm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          have h1 : m.val ≠ d₀ := fun h ↦ hm.1 (Fin.ext h)
          have h2 : m.val ≠ d₀ + 1 := fun h ↦ hm.2 (Fin.ext h)
          simp [h1, h2]
      change (∑ m : Fin (d₀ + 1 + 1),
          (if m.val = d₀ then (1 : ℝ) else if m.val = d₀ + 1 then w (Fin.last k) else 0) *
            (runSubAHAT (r := 1) (Ts (Fin.last k))).eval (prev.eval x) i m) = _
      rw [hsum, hrun_coord i1, hrun_coord i2]
      have hn1 : ¬ i1.val < d₀ := by dsimp [i1]; omega
      have hn2 : ¬ i2.val < d₀ := by dsimp [i2]; omega
      have hne2 : i2.val ≠ d₀ := by dsimp [i2]; omega
      simp only [hn1, hn2, hne2, ↓reduceDIte, ↓reduceIte, one_mul, i1]
      rw [(hprev i).2, Fin.sum_univ_castSucc]

/-! ### 2. Base Encoding and AHAT Layers for `X` and `U` -/

/-- Token embedding `f : α → ℝ^(6 + m + 2p)` placing one-hot letter indicators at `6 + eα a`. -/
noncomputable def ahatTokenEmb {α : Type*} {m : ℕ} (eα : α ≃ Fin m) (p : ℕ) (a : α) :
    EuclideanSpace ℝ (Fin (6 + m + 2 * p)) :=
  eVec fun k ↦ if k.val = 6 + (eα a).val then 1 else 0

/-- Positional encoding `p(i, n) ∈ ℝ^(6 + m + 2p)` storing `(i, 1/(i+1), (-1)^i, cos α_i, sin α_i,
i^2)` in coordinates `0..5`, and `(θ_n(i), θ_n(n))` for each `Θ ∈ Ps` in coordinates
`6 + m + 2r` and `6 + m + 2r + 1`. -/
noncomputable def ahatPosEnc (m : ℕ) (Ps : List UnaryNumPred) (i n : ℕ) :
    EuclideanSpace ℝ (Fin (6 + m + 2 * Ps.length)) :=
  eVec fun k ↦
    if k.val = 0 then (i : ℝ)
    else if k.val = 1 then 1 / ((i : ℝ) + 1)
    else if k.val = 2 then (-1 : ℝ) ^ i
    else if k.val = 3 then Real.cos (uhatAngle i)
    else if k.val = 4 then Real.sin (uhatAngle i)
    else if k.val = 5 then (i : ℝ) ^ 2
    else if h : 6 + m ≤ k.val then
      let off := k.val - (6 + m)
      let r := off / 2
      have hr : r < Ps.length := by have := k.isLt; omega
      if off % 2 = 0 then
        if hn : 0 < n ∧ i ≤ n then
          if Ps[r]'hr |>.eval n hn.1 ⟨i, by omega⟩ then 1 else 0
        else 0
      else
        if hn : 0 < n then
          if Ps[r]'hr |>.eval n hn ⟨n, Nat.lt_succ_self n⟩ then 1 else 0
        else 0
    else 0

/-- Base input vector sequence `v_i = f(w_i) + p(i, |w|)` for AHAT simulation of `LTL(C, +)`. -/
noncomputable def ahatBaseSeq {α : Type*} {m : ℕ} (eα : α ≃ Fin m) (Ps : List UnaryNumPred)
    (w : List α) : Fin w.length → EuclideanSpace ℝ (Fin (6 + m + 2 * Ps.length)) :=
  fun i ↦ ahatTokenEmb eα Ps.length w[i] + ahatPosEnc m Ps i.val w.length

/-- Definitional formula for `ahatBaseSeq`. -/
theorem ahatBaseSeq_eq {α : Type*} {m : ℕ} (eα : α ≃ Fin m) (Ps : List UnaryNumPred)
    (w : List α) :
    (fun i : Fin w.length ↦ ahatTokenEmb eα Ps.length w[i] + ahatPosEnc m Ps i.val w.length) =
      ahatBaseSeq eα Ps w := by
  rfl

/-- Coordinate `0` of `ahatBaseSeq` is `i`. -/
theorem ahatBaseSeq_pos {α : Type*} {m : ℕ} (eα : α ≃ Fin m) (Ps : List UnaryNumPred)
    (w : List α) (i : Fin w.length) :
    ahatBaseSeq eα Ps w i ⟨0, by omega⟩ = (i.val : ℝ) := by
  have hne : (0 : ℕ) ≠ 6 + (eα w[i.val]).val := by omega
  simp [ahatBaseSeq, ahatTokenEmb, ahatPosEnc, hne]

/-- Coordinate `1` of `ahatBaseSeq` is `1 / (i + 1)`. -/
theorem ahatBaseSeq_inv {α : Type*} {m : ℕ} (eα : α ≃ Fin m) (Ps : List UnaryNumPred)
    (w : List α) (i : Fin w.length) :
    ahatBaseSeq eα Ps w i ⟨1, by omega⟩ = 1 / ((i.val : ℝ) + 1) := by
  have hne : (1 : ℕ) ≠ 6 + (eα w[i.val]).val := by omega
  simp [ahatBaseSeq, ahatTokenEmb, ahatPosEnc, hne]

/-- Coordinate `2` of `ahatBaseSeq` is `(-1)^i`. -/
theorem ahatBaseSeq_sign {α : Type*} {m : ℕ} (eα : α ≃ Fin m) (Ps : List UnaryNumPred)
    (w : List α) (i : Fin w.length) :
    ahatBaseSeq eα Ps w i ⟨2, by omega⟩ = (-1 : ℝ) ^ i.val := by
  have hne : (2 : ℕ) ≠ 6 + (eα w[i.val]).val := by omega
  simp [ahatBaseSeq, ahatTokenEmb, ahatPosEnc, hne]

/-- Coordinate `3` of `ahatBaseSeq` is `cos (uhatAngle i)`. -/
theorem ahatBaseSeq_cos {α : Type*} {m : ℕ} (eα : α ≃ Fin m) (Ps : List UnaryNumPred)
    (w : List α) (i : Fin w.length) :
    ahatBaseSeq eα Ps w i ⟨3, by omega⟩ = Real.cos (uhatAngle i.val) := by
  have hne : (3 : ℕ) ≠ 6 + (eα w[i.val]).val := by omega
  simp [ahatBaseSeq, ahatTokenEmb, ahatPosEnc, hne]

/-- Coordinate `4` of `ahatBaseSeq` is `sin (uhatAngle i)`. -/
theorem ahatBaseSeq_sin {α : Type*} {m : ℕ} (eα : α ≃ Fin m) (Ps : List UnaryNumPred)
    (w : List α) (i : Fin w.length) :
    ahatBaseSeq eα Ps w i ⟨4, by omega⟩ = Real.sin (uhatAngle i.val) := by
  have hne : (4 : ℕ) ≠ 6 + (eα w[i.val]).val := by omega
  simp [ahatBaseSeq, ahatTokenEmb, ahatPosEnc, hne]

/-- Coordinate `5` of `ahatBaseSeq` is `i^2`. -/
theorem ahatBaseSeq_sq {α : Type*} {m : ℕ} (eα : α ≃ Fin m) (Ps : List UnaryNumPred)
    (w : List α) (i : Fin w.length) :
    ahatBaseSeq eα Ps w i ⟨5, by omega⟩ = (i.val : ℝ) ^ 2 := by
  have hne : (5 : ℕ) ≠ 6 + (eα w[i.val]).val := by omega
  simp [ahatBaseSeq, ahatTokenEmb, ahatPosEnc, hne]

/-- Coordinate `6 + eα a` of `ahatBaseSeq` is the indicator `𝕀{w[i] = a}`. -/
theorem ahatBaseSeq_letter {α : Type*} [DecidableEq α] {m : ℕ} (eα : α ≃ Fin m)
    (Ps : List UnaryNumPred) (w : List α) (a : α) (i : Fin w.length) :
    ahatBaseSeq eα Ps w i ⟨6 + (eα a).val, by have := (eα a).isLt; omega⟩ =
      if w[i.val] = a then 1 else 0 := by
  have hlt : (eα a).val < m := (eα a).isLt
  have hnot : ¬ 6 + m ≤ 6 + (eα a).val := by omega
  have h0 : 6 + (eα a).val ≠ 0 := by omega
  have h1 : 6 + (eα a).val ≠ 1 := by omega
  have h2 : 6 + (eα a).val ≠ 2 := by omega
  have h3 : 6 + (eα a).val ≠ 3 := by omega
  have h4 : 6 + (eα a).val ≠ 4 := by omega
  have h5 : 6 + (eα a).val ≠ 5 := by omega
  have hiff : 6 + (eα a).val = 6 + (eα w[i.val]).val ↔ w[i.val] = a := by
    constructor
    · intro h
      have hev : (eα a).val = (eα w[i.val]).val := by omega
      exact (eα.injective (Fin.ext hev)).symm
    · intro h; rw [h]
  simp only [ahatBaseSeq, PiLp.add_apply, ahatTokenEmb, ahatPosEnc, eVec_apply, h0, h1, h2, h3,
    h4, h5, hnot, ↓reduceIte, ↓reduceDIte, add_zero, Fin.getElem_fin, hiff]

/-- Coordinate `6 + m + 2r` of `ahatBaseSeq` is `𝕀{(Ps[r]).eval |w| i}`. -/
theorem ahatBaseSeq_pred {α : Type*} {m : ℕ} (eα : α ≃ Fin m) (Ps : List UnaryNumPred)
    (w : List α) (hw : w ≠ []) (r : Fin Ps.length) (i : Fin w.length) :
    ahatBaseSeq eα Ps w i ⟨6 + m + 2 * r.val, by have := r.isLt; omega⟩ =
      if (Ps[r]).eval w.length (List.length_pos_of_ne_nil hw) i.castSucc = true then 1 else 0 := by
  have hn : 0 < w.length := List.length_pos_of_ne_nil hw
  have hi : i.val ≤ w.length := le_of_lt i.isLt
  have hge : 6 + m ≤ 6 + m + 2 * r.val := by omega
  have htok : 6 + m + 2 * r.val ≠ 6 + (eα w[i.val]).val := by have := (eα w[i.val]).isLt; omega
  have h0 : 6 + m + 2 * r.val ≠ 0 := by omega
  have h1 : 6 + m + 2 * r.val ≠ 1 := by omega
  have h2 : 6 + m + 2 * r.val ≠ 2 := by omega
  have h3 : 6 + m + 2 * r.val ≠ 3 := by omega
  have h4 : 6 + m + 2 * r.val ≠ 4 := by omega
  have h5 : 6 + m + 2 * r.val ≠ 5 := by omega
  have hoff : (6 + m + 2 * r.val - (6 + m)) % 2 = 0 := by omega
  have hdiv : (6 + m + 2 * r.val - (6 + m)) / 2 = r.val := by omega
  simp only [ahatBaseSeq, PiLp.add_apply, ahatTokenEmb, ahatPosEnc, eVec_apply, htok, h0, h1, h2,
    h3, h4, h5, hge, hoff, hn, hi, and_self, ↓reduceIte, ↓reduceDIte, zero_add, Fin.getElem_fin]
  have hr : Ps[(6 + m + 2 * r.val - (6 + m)) / 2]'(by have := r.isLt; omega) = Ps[r.val] := by
    congr 1
  rw [hr]
  rfl

/-- Coordinate `6 + m + 2r + 1` of `ahatBaseSeq` is `𝕀{(Ps[r]).eval |w| |w|}`. -/
theorem ahatBaseSeq_predLast {α : Type*} {m : ℕ} (eα : α ≃ Fin m) (Ps : List UnaryNumPred)
    (w : List α) (hw : w ≠ []) (r : Fin Ps.length) (i : Fin w.length) :
    ahatBaseSeq eα Ps w i ⟨6 + m + 2 * r.val + 1, by have := r.isLt; omega⟩ =
      if (Ps[r]).eval w.length (List.length_pos_of_ne_nil hw)
        ⟨w.length, Nat.lt_succ_self w.length⟩ = true then 1 else 0 := by
  have hn : 0 < w.length := List.length_pos_of_ne_nil hw
  have hge : 6 + m ≤ 6 + m + 2 * r.val + 1 := by omega
  have htok : 6 + m + 2 * r.val + 1 ≠ 6 + (eα w[i.val]).val := by
    have := (eα w[i.val]).isLt; omega
  have h0 : 6 + m + 2 * r.val + 1 ≠ 0 := by omega
  have h1 : 6 + m + 2 * r.val + 1 ≠ 1 := by omega
  have h2 : 6 + m + 2 * r.val + 1 ≠ 2 := by omega
  have h3 : 6 + m + 2 * r.val + 1 ≠ 3 := by omega
  have h4 : 6 + m + 2 * r.val + 1 ≠ 4 := by omega
  have h5 : 6 + m + 2 * r.val + 1 ≠ 5 := by omega
  have hoff : (6 + m + 2 * r.val + 1 - (6 + m)) % 2 ≠ 0 := by omega
  have hdiv : (6 + m + 2 * r.val + 1 - (6 + m)) / 2 = r.val := by omega
  simp only [ahatBaseSeq, PiLp.add_apply, ahatTokenEmb, ahatPosEnc, eVec_apply, htok, h0, h1, h2,
    h3, h4, h5, hge, hoff, hn, ↓reduceIte, ↓reduceDIte, zero_add, Fin.getElem_fin]
  have hr : Ps[(6 + m + 2 * r.val + 1 - (6 + m)) / 2]'(by have := r.isLt; omega) = Ps[r.val] := by
    congr 1
  rw [hr]

/-- Standard AHAT layer for `X` (next): preserves coordinates `< d₀` and puts the attended value of
coordinate `d₀` into coordinate `d₀`. For `i + 1 < n`, uniquely attends to `j = i + 1`. -/
noncomputable def nextShiftLayerAHAT {d₀ : ℕ} : AHATLayer (d₀ + 1) (d₀ + 1) :=
  let A : EuclideanSpace ℝ (Fin (d₀ + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkAffineMap
      (fun r k ↦
        if r.val = 0 ∧ k.val = 3 then 1
        else if r.val = 1 ∧ k.val = 4 then 1
        else if r.val = 2 ∧ k.val = 2 then -10
        else 0)
      (fun _ ↦ 0)
  let B : EuclideanSpace ℝ (Fin (d₀ + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkAffineMap
      (fun r k ↦
        if r.val = 0 ∧ k.val = 3 then 1
        else if r.val = 1 ∧ k.val = 4 then 1
        else if r.val = 2 ∧ k.val = 2 then 1
        else 0)
      (fun _ ↦ 0)
  let C : (EuclideanSpace ℝ (Fin (d₀ + 1)) × EuclideanSpace ℝ (Fin (d₀ + 1))) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkPairAffineMap
      (fun r k ↦ if r.val < d₀ ∧ k = r then 1 else 0)
      (fun r k ↦ if r.val = d₀ ∧ k.val = d₀ then 1 else 0)
      (fun _ ↦ 0)
  .standard false A B C

/-- Evaluation specification of `nextShiftLayerAHAT`. -/
theorem eval_nextShiftLayerAHAT {d₀ n : ℕ} (hd₀ : 6 ≤ d₀)
    (v : Fin n → EuclideanSpace ℝ (Fin (d₀ + 1)))
    (hsign : ∀ j : Fin n, v j ⟨2, by omega⟩ = (-1 : ℝ) ^ j.val)
    (hcos : ∀ j : Fin n, v j ⟨3, by omega⟩ = Real.cos (uhatAngle j.val))
    (hsin : ∀ j : Fin n, v j ⟨4, by omega⟩ = Real.sin (uhatAngle j.val))
    (i : Fin n) :
    eTake (d := d₀) (r := 1) (nextShiftLayerAHAT.eval v i) = eTake (d := d₀) (r := 1) (v i) ∧
    (∀ h : i.val + 1 < n,
      nextShiftLayerAHAT.eval v i ⟨d₀, Nat.lt_succ_self d₀⟩ =
        v ⟨i.val + 1, h⟩ ⟨d₀, Nat.lt_succ_self d₀⟩) := by
  have hpres :
      eTake (d := d₀) (r := 1) (nextShiftLayerAHAT.eval v i) = eTake (d := d₀) (r := 1) (v i) := by
    apply eVec_ext
    intro a
    rw [eTake_apply, nextShiftLayerAHAT, AHATLayer.eval_standard]
    simp only [mkPairAffineMap_apply, Fin.val_castAdd, a.isLt, true_and,
      show a.val ≠ d₀ by omega, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single (Fin.castAdd 1 a)]
    · simp [eTake_apply]
    · intro k _ hk; simp [hk]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  refine ⟨hpres, fun hi ↦ ?_⟩
  let A : EuclideanSpace ℝ (Fin (d₀ + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkAffineMap
      (fun r k ↦
        if r.val = 0 ∧ k.val = 3 then 1
        else if r.val = 1 ∧ k.val = 4 then 1
        else if r.val = 2 ∧ k.val = 2 then -10
        else 0)
      (fun _ ↦ 0)
  let B : EuclideanSpace ℝ (Fin (d₀ + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkAffineMap
      (fun r k ↦
        if r.val = 0 ∧ k.val = 3 then 1
        else if r.val = 1 ∧ k.val = 4 then 1
        else if r.val = 2 ∧ k.val = 2 then 1
        else 0)
      (fun _ ↦ 0)
  have hscore : ∀ j : Fin n, inner ℝ (A (v i)) (B (v j)) =
      Real.cos (uhatAngle i.val - uhatAngle j.val) + (-1 : ℝ) ^ (i.val + j.val + 1) * 10 := by
    intro j
    rw [inner_eq_sum]
    have hA : ∀ r : Fin (d₀ + 1), A (v i) r =
        if r.val = 0 then Real.cos (uhatAngle i.val)
        else if r.val = 1 then Real.sin (uhatAngle i.val)
        else if r.val = 2 then -10 * (-1 : ℝ) ^ i.val
        else 0 := by
      intro r
      simp only [A, mkAffineMap_apply, add_zero]
      by_cases h0 : r.val = 0
      · simp only [h0, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (⟨3, by omega⟩ : Fin (d₀ + 1))]
        · simp [hcos i]
        · intro k _ hk; have hne : k.val ≠ 3 := fun h ↦ hk (Fin.ext h); simp [hne]
        · intro h3; exact absurd (Finset.mem_univ _) h3
      · by_cases h1 : r.val = 1
        · simp only [h1, true_and, false_and, show (1 : ℕ) ≠ 0 by omega,
            show (1 : ℕ) ≠ 2 by omega, ↓reduceIte]
          rw [Finset.sum_eq_single (⟨4, by omega⟩ : Fin (d₀ + 1))]
          · simp [hsin i]
          · intro k _ hk; have hne : k.val ≠ 4 := fun h ↦ hk (Fin.ext h); simp [hne]
          · intro h4; exact absurd (Finset.mem_univ _) h4
        · by_cases h2 : r.val = 2
          · simp only [h2, true_and, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
              false_and, ↓reduceIte]
            rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin (d₀ + 1))]
            · simp [hsign i]
            · intro k _ hk; have hne : k.val ≠ 2 := fun h ↦ hk (Fin.ext h); simp [hne]
            · intro h2'; exact absurd (Finset.mem_univ _) h2'
          · simp [h0, h1, h2]
    have hB : ∀ r : Fin (d₀ + 1), B (v j) r =
        if r.val = 0 then Real.cos (uhatAngle j.val)
        else if r.val = 1 then Real.sin (uhatAngle j.val)
        else if r.val = 2 then (-1 : ℝ) ^ j.val
        else 0 := by
      intro r
      simp only [B, mkAffineMap_apply, add_zero]
      by_cases h0 : r.val = 0
      · simp only [h0, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (⟨3, by omega⟩ : Fin (d₀ + 1))]
        · simp [hcos j]
        · intro k _ hk; have hne : k.val ≠ 3 := fun h ↦ hk (Fin.ext h); simp [hne]
        · intro h3; exact absurd (Finset.mem_univ _) h3
      · by_cases h1 : r.val = 1
        · simp only [h1, true_and, false_and, show (1 : ℕ) ≠ 0 by omega,
            show (1 : ℕ) ≠ 2 by omega, ↓reduceIte]
          rw [Finset.sum_eq_single (⟨4, by omega⟩ : Fin (d₀ + 1))]
          · simp [hsin j]
          · intro k _ hk; have hne : k.val ≠ 4 := fun h ↦ hk (Fin.ext h); simp [hne]
          · intro h4; exact absurd (Finset.mem_univ _) h4
        · by_cases h2 : r.val = 2
          · simp only [h2, true_and, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
              false_and, ↓reduceIte]
            rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin (d₀ + 1))]
            · simp [hsign j]
            · intro k _ hk; have hne : k.val ≠ 2 := fun h ↦ hk (Fin.ext h); simp [hne]
            · intro h2'; exact absurd (Finset.mem_univ _) h2'
          · simp [h0, h1, h2]
    let r0 : Fin (d₀ + 1) := ⟨0, by omega⟩
    let r1 : Fin (d₀ + 1) := ⟨1, by omega⟩
    let r2 : Fin (d₀ + 1) := ⟨2, by omega⟩
    have hsum : (∑ r : Fin (d₀ + 1), A (v i) r * B (v j) r) =
        A (v i) r0 * B (v j) r0 + A (v i) r1 * B (v j) r1 + A (v i) r2 * B (v j) r2 := by
      rw [← Finset.sum_subset (s₁ := {r0, r1, r2}) (Finset.subset_univ _)]
      · have h01 : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
        have h02 : r0 ≠ r2 := by intro h; have := congrArg Fin.val h; simp [r0, r2] at this
        have h12 : r1 ≠ r2 := by intro h; have := congrArg Fin.val h; simp [r1, r2] at this
        rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]; ring
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have h0 : r.val ≠ 0 := fun h ↦ hr.1 (Fin.ext h)
        have h1 : r.val ≠ 1 := fun h ↦ hr.2.1 (Fin.ext h)
        have h2 : r.val ≠ 2 := fun h ↦ hr.2.2 (Fin.ext h)
        simp [hA r, h0, h1, h2]
    rw [hsum, hA r0, hB r0, hA r1, hB r1, hA r2, hB r2]
    simp only [r0, r1, r2, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
      show (2 : ℕ) ≠ 1 by omega]
    rw [Real.cos_sub, pow_add, pow_add, pow_one]
    ring
  rw [nextShiftLayerAHAT, AHATLayer.eval_standard_singleton _ _ _ v i ⟨i.val + 1, hi⟩]
  · simp only [mkPairAffineMap_apply, lt_irrefl, false_and, ↓reduceIte, zero_mul,
      Finset.sum_const_zero, zero_add, true_and, add_zero]
    rw [Finset.sum_eq_single (⟨d₀, Nat.lt_succ_self d₀⟩ : Fin (d₀ + 1))]
    · simp
    · intro k _ hk; have hne : k.val ≠ d₀ := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro hd; exact absurd (Finset.mem_univ _) hd
  · intro j hj
    rw [hscore j, hscore ⟨i.val + 1, hi⟩]
    exact nextScore_strict_max i j hi hj

/-- Output coordinate `d₀` of `nextShiftLayerAHAT` stays in `[0, 1]` whenever input values do. -/
theorem eval_nextShiftLayerAHAT_bounds {d₀ n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin (d₀ + 1)))
    (hb0 : ∀ j : Fin n, 0 ≤ v j ⟨d₀, Nat.lt_succ_self d₀⟩)
    (hb1 : ∀ j : Fin n, v j ⟨d₀, Nat.lt_succ_self d₀⟩ ≤ 1) (i : Fin n) :
    0 ≤ nextShiftLayerAHAT.eval v i ⟨d₀, Nat.lt_succ_self d₀⟩ ∧
    nextShiftLayerAHAT.eval v i ⟨d₀, Nat.lt_succ_self d₀⟩ ≤ 1 := by
  let A : EuclideanSpace ℝ (Fin (d₀ + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkAffineMap
      (fun r k ↦
        if r.val = 0 ∧ k.val = 3 then 1
        else if r.val = 1 ∧ k.val = 4 then 1
        else if r.val = 2 ∧ k.val = 2 then -10
        else 0)
      (fun _ ↦ 0)
  let B : EuclideanSpace ℝ (Fin (d₀ + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkAffineMap
      (fun r k ↦
        if r.val = 0 ∧ k.val = 3 then 1
        else if r.val = 1 ∧ k.val = 4 then 1
        else if r.val = 2 ∧ k.val = 2 then 1
        else 0)
      (fun _ ↦ 0)
  rw [nextShiftLayerAHAT, AHATLayer.eval_standard]
  simp only [mkPairAffineMap_apply, lt_irrefl, false_and, ↓reduceIte, zero_mul,
    Finset.sum_const_zero, zero_add, true_and, add_zero]
  rw [Finset.sum_eq_single (⟨d₀, Nat.lt_succ_self d₀⟩ : Fin (d₀ + 1))]
  · simp only [↓reduceIte, one_mul, PiLp.smul_apply, smul_eq_mul]
    set S := argmaxSet (attnDomain false i) (attnDomain_nonempty false i)
      fun j ↦ inner ℝ (A (v i)) (B (v j))
    have hS : S.Nonempty := argmaxSet_nonempty _ _ _
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hsum_apply : (∑ j ∈ S, v j) ⟨d₀, Nat.lt_succ_self d₀⟩ =
        ∑ j ∈ S, v j ⟨d₀, Nat.lt_succ_self d₀⟩ := by
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, PiLp.add_apply, ih, Finset.sum_cons]
    rw [hsum_apply]
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hcard_pos.le)
        (Finset.sum_nonneg fun j _ ↦ hb0 j)
    · have hle : (∑ j ∈ S, v j ⟨d₀, Nat.lt_succ_self d₀⟩) ≤ (S.card : ℝ) := by
        calc _ ≤ ∑ _ ∈ S, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hb1 j
          _ = (S.card : ℝ) := by simp
      calc (S.card : ℝ)⁻¹ * ∑ j ∈ S, v j ⟨d₀, Nat.lt_succ_self d₀⟩
          ≤ (S.card : ℝ)⁻¹ * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcard_pos.le)
        _ = 1 := inv_mul_cancel₀ hcard_pos.ne'
  · intro k _ hk; have hne : k.val ≠ d₀ := fun h ↦ hk (Fin.ext h); simp [hne]
  · intro hd; exact absurd (Finset.mem_univ _) hd

/-- Standard AHAT layer for `U` (until): on `ℝ^(d₀ + 2)` where coord `d₀` holds `ψ` and coord
`d₀ + 1` holds `χ' = (φ ∧ ¬ψ)'` (zeroed at `n - 1`), preserves coords `< d₀` and places `ψ(j₀)` in
coord `d₀`, where `j₀` is the unique minimal `j ≥ i` with `χ'(j) = 0`. -/
noncomputable def untilAttnLayerAHAT {d₀ : ℕ} : AHATLayer (d₀ + 2) (d₀ + 1) :=
  let A : EuclideanSpace ℝ (Fin (d₀ + 2)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 2)) :=
    mkAffineMap
      (fun r k ↦
        if r.val = 0 ∧ k.val = 3 then 1
        else if r.val = 1 ∧ k.val = 4 then 1
        else 0)
      (fun r ↦ if r.val = 2 then -10 else 0)
  let B : EuclideanSpace ℝ (Fin (d₀ + 2)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 2)) :=
    mkAffineMap
      (fun r k ↦
        if r.val = 0 ∧ k.val = 3 then 1
        else if r.val = 1 ∧ k.val = 4 then 1
        else if r.val = 2 ∧ k.val = d₀ + 1 then 1
        else 0)
      (fun _ ↦ 0)
  let C : (EuclideanSpace ℝ (Fin (d₀ + 2)) × EuclideanSpace ℝ (Fin (d₀ + 2))) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkPairAffineMap
      (fun r k ↦ if r.val < d₀ ∧ k.val = r.val then 1 else 0)
      (fun r k ↦ if r.val = d₀ ∧ k.val = d₀ then 1 else 0)
      (fun _ ↦ 0)
  .standard false A B C

/-- Evaluation specification of `untilAttnLayerAHAT`. -/
theorem eval_untilAttnLayerAHAT {d₀ n : ℕ} (hd₀ : 6 ≤ d₀)
    (v : Fin n → EuclideanSpace ℝ (Fin (d₀ + 2)))
    (hcos : ∀ j : Fin n, v j ⟨3, by omega⟩ = Real.cos (uhatAngle j.val))
    (hsin : ∀ j : Fin n, v j ⟨4, by omega⟩ = Real.sin (uhatAngle j.val))
    (hb : ∀ j : Fin n, v j ⟨d₀ + 1, by omega⟩ = 0 ∨ v j ⟨d₀ + 1, by omega⟩ = 1)
    (i j₀ : Fin n) (hij₀ : i ≤ j₀) (hj₀ : v j₀ ⟨d₀ + 1, by omega⟩ = 0)
    (hmin : ∀ k : Fin n, i ≤ k → k < j₀ → v k ⟨d₀ + 1, by omega⟩ = 1) :
    eTake (d := d₀) (r := 1) (untilAttnLayerAHAT.eval v i) = eTake (d := d₀) (r := 2) (v i) ∧
    untilAttnLayerAHAT.eval v i ⟨d₀, Nat.lt_succ_self d₀⟩ = v j₀ ⟨d₀, by omega⟩ := by
  let A : EuclideanSpace ℝ (Fin (d₀ + 2)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 2)) :=
    mkAffineMap
      (fun r k ↦
        if r.val = 0 ∧ k.val = 3 then 1
        else if r.val = 1 ∧ k.val = 4 then 1
        else 0)
      (fun r ↦ if r.val = 2 then -10 else 0)
  let B : EuclideanSpace ℝ (Fin (d₀ + 2)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 2)) :=
    mkAffineMap
      (fun r k ↦
        if r.val = 0 ∧ k.val = 3 then 1
        else if r.val = 1 ∧ k.val = 4 then 1
        else if r.val = 2 ∧ k.val = d₀ + 1 then 1
        else 0)
      (fun _ ↦ 0)
  have hscore : ∀ j : Fin n, inner ℝ (A (v i)) (B (v j)) =
      Real.cos (uhatAngle i.val - uhatAngle j.val) - 10 * v j ⟨d₀ + 1, by omega⟩ := by
    intro j
    rw [inner_eq_sum]
    have hA : ∀ r : Fin (d₀ + 2), A (v i) r =
        if r.val = 0 then Real.cos (uhatAngle i.val)
        else if r.val = 1 then Real.sin (uhatAngle i.val)
        else if r.val = 2 then -10
        else 0 := by
      intro r
      simp only [A, mkAffineMap_apply]
      by_cases h0 : r.val = 0
      · simp only [h0, true_and, show (0 : ℕ) ≠ 2 by omega, ↓reduceIte, add_zero]
        rw [Finset.sum_eq_single (⟨3, by omega⟩ : Fin (d₀ + 2))]
        · simp [hcos i]
        · intro k _ hk; have hne : k.val ≠ 3 := fun h ↦ hk (Fin.ext h); simp [hne]
        · intro h3; exact absurd (Finset.mem_univ _) h3
      · by_cases h1 : r.val = 1
        · simp only [h1, true_and, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 by omega,
            false_and, ↓reduceIte, add_zero]
          rw [Finset.sum_eq_single (⟨4, by omega⟩ : Fin (d₀ + 2))]
          · simp [hsin i]
          · intro k _ hk; have hne : k.val ≠ 4 := fun h ↦ hk (Fin.ext h); simp [hne]
          · intro h4; exact absurd (Finset.mem_univ _) h4
        · by_cases h2 : r.val = 2
          · simp [h2]
          · simp [h0, h1, h2]
    have hB : ∀ r : Fin (d₀ + 2), B (v j) r =
        if r.val = 0 then Real.cos (uhatAngle j.val)
        else if r.val = 1 then Real.sin (uhatAngle j.val)
        else if r.val = 2 then v j ⟨d₀ + 1, by omega⟩
        else 0 := by
      intro r
      simp only [B, mkAffineMap_apply, add_zero]
      by_cases h0 : r.val = 0
      · simp only [h0, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (⟨3, by omega⟩ : Fin (d₀ + 2))]
        · simp [hcos j]
        · intro k _ hk; have hne : k.val ≠ 3 := fun h ↦ hk (Fin.ext h); simp [hne]
        · intro h3; exact absurd (Finset.mem_univ _) h3
      · by_cases h1 : r.val = 1
        · simp only [h1, true_and, show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ 2 by omega,
            false_and, ↓reduceIte]
          rw [Finset.sum_eq_single (⟨4, by omega⟩ : Fin (d₀ + 2))]
          · simp [hsin j]
          · intro k _ hk; have hne : k.val ≠ 4 := fun h ↦ hk (Fin.ext h); simp [hne]
          · intro h4; exact absurd (Finset.mem_univ _) h4
        · by_cases h2 : r.val = 2
          · simp only [h2, true_and, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
              false_and, ↓reduceIte]
            rw [Finset.sum_eq_single (⟨d₀ + 1, by omega⟩ : Fin (d₀ + 2))]
            · simp
            · intro k _ hk; have hne : k.val ≠ d₀ + 1 := fun h ↦ hk (Fin.ext h); simp [hne]
            · intro hd; exact absurd (Finset.mem_univ _) hd
          · simp [h0, h1, h2]
    let r0 : Fin (d₀ + 2) := ⟨0, by omega⟩
    let r1 : Fin (d₀ + 2) := ⟨1, by omega⟩
    let r2 : Fin (d₀ + 2) := ⟨2, by omega⟩
    have hsum : (∑ r : Fin (d₀ + 2), A (v i) r * B (v j) r) =
        A (v i) r0 * B (v j) r0 + A (v i) r1 * B (v j) r1 + A (v i) r2 * B (v j) r2 := by
      rw [← Finset.sum_subset (s₁ := {r0, r1, r2}) (Finset.subset_univ _)]
      · have h01 : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
        have h02 : r0 ≠ r2 := by intro h; have := congrArg Fin.val h; simp [r0, r2] at this
        have h12 : r1 ≠ r2 := by intro h; have := congrArg Fin.val h; simp [r1, r2] at this
        rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]; ring
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have h0 : r.val ≠ 0 := fun h ↦ hr.1 (Fin.ext h)
        have h1 : r.val ≠ 1 := fun h ↦ hr.2.1 (Fin.ext h)
        have h2 : r.val ≠ 2 := fun h ↦ hr.2.2 (Fin.ext h)
        simp [hA r, h0, h1, h2]
    rw [hsum, hA r0, hB r0, hA r1, hB r1, hA r2, hB r2]
    simp only [r0, r1, r2, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
      show (2 : ℕ) ≠ 1 by omega]
    rw [Real.cos_sub]
    ring
  have hev : untilAttnLayerAHAT.eval v i =
      mkPairAffineMap
        (fun r k : Fin _ ↦ if r.val < d₀ ∧ k.val = r.val then 1 else 0)
        (fun r k : Fin _ ↦ if r.val = d₀ ∧ k.val = d₀ then 1 else 0)
        (fun _ ↦ 0) (v i, v j₀) := by
    rw [untilAttnLayerAHAT, AHATLayer.eval_standard_singleton _ _ _ v i j₀]
    intro j hj
    rw [hscore j, hscore j₀]
    exact untilScore_strict_max (fun k ↦ v k ⟨d₀ + 1, by omega⟩) hb i j₀ hij₀ hj₀ hmin j hj
  constructor
  · apply eVec_ext
    intro a
    rw [eTake_apply, hev, mkPairAffineMap_apply]
    simp only [Fin.val_castAdd, a.isLt, true_and, show a.val ≠ d₀ by omega, false_and, ↓reduceIte,
      zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single (⟨a.val, by omega⟩ : Fin (d₀ + 2))]
    · simp only [↓reduceIte, one_mul, eTake_apply]; rfl
    · intro k _ hk; have hne : k.val ≠ a.val := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  · rw [hev, mkPairAffineMap_apply]
    simp only [lt_irrefl, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add,
      true_and, add_zero]
    rw [Finset.sum_eq_single (⟨d₀, by omega⟩ : Fin (d₀ + 2))]
    · simp
    · intro k _ hk; have hne : k.val ≠ d₀ := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro hd; exact absurd (Finset.mem_univ _) hd

/-! ### 3. Counting-Term AHAT (`←#φ` and `→#φ`, `main.tex:707-736`) -/

/-- Future-masked equal-weight averaging layer: preserves `0..d₀` and appends
`y_i = (1 / (i + 1)) * ∑_{j ≤ i} v_j(d₀)` at coordinate `d₀ + 1`. -/
noncomputable def prefixAvgLayerAHAT {d₀ : ℕ} : AHATLayer (d₀ + 1) (d₀ + 2) :=
  let zeroAff : EuclideanSpace ℝ (Fin (d₀ + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkAffineMap (fun _ _ ↦ 0) (fun _ ↦ 0)
  let C : (EuclideanSpace ℝ (Fin (d₀ + 1)) × EuclideanSpace ℝ (Fin (d₀ + 1))) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin (d₀ + 2)) :=
    mkPairAffineMap
      (fun r k ↦ if r.val < d₀ + 1 ∧ k.val = r.val then 1 else 0)
      (fun r k ↦ if r.val = d₀ + 1 ∧ k.val = d₀ then 1 else 0)
      (fun _ ↦ 0)
  .standard true zeroAff zeroAff C

/-- Evaluation specification of `prefixAvgLayerAHAT`. -/
theorem eval_prefixAvgLayerAHAT {d₀ n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin (d₀ + 1))) (i : Fin n) :
    eTake (d := d₀ + 1) (r := 1) (prefixAvgLayerAHAT.eval v i) = v i ∧
    prefixAvgLayerAHAT.eval v i ⟨d₀ + 1, Nat.lt_succ_self _⟩ =
      ((i.val : ℝ) + 1)⁻¹ *
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), v j ⟨d₀, Nat.lt_succ_self d₀⟩ := by
  let zeroAff : EuclideanSpace ℝ (Fin (d₀ + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 1)) :=
    mkAffineMap (fun _ _ ↦ 0) (fun _ ↦ 0)
  have hS : argmaxSet (attnDomain true i) (attnDomain_nonempty true i)
      (fun j ↦ inner ℝ (zeroAff (v i)) (zeroAff (v j))) =
      Finset.univ.filter (fun j : Fin n ↦ j ≤ i) := by
    ext j
    rw [mem_argmaxSet_iff, attnDomain_true]
    have hz : ∀ k : Fin n, inner ℝ (zeroAff (v i)) (zeroAff (v k)) = 0 := fun k ↦ by
      rw [inner_eq_sum]; simp [zeroAff]
    simp [hz]
  have hcard : (Finset.univ.filter (fun j : Fin n ↦ j ≤ i)).card = i.val + 1 := by
    have heq : Finset.univ.filter (fun j : Fin n ↦ j ≤ i) = Finset.Iic i := by
      ext j; simp
    rw [heq, Fin.card_Iic]
  constructor
  · apply eVec_ext
    intro a
    rw [eTake_apply, prefixAvgLayerAHAT, AHATLayer.eval_standard, mkPairAffineMap_apply]
    simp only [Fin.val_castAdd, a.isLt, true_and, show a.val ≠ d₀ + 1 by omega, false_and,
      ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single a]
    · simp
    · intro k _ hk; have hne : k.val ≠ a.val := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · rw [prefixAvgLayerAHAT, AHATLayer.eval_standard, mkPairAffineMap_apply]
    simp only [lt_irrefl, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add,
      true_and, add_zero]
    rw [Finset.sum_eq_single (⟨d₀, Nat.lt_succ_self d₀⟩ : Fin (d₀ + 1))]
    · simp only [↓reduceIte, one_mul, PiLp.smul_apply, smul_eq_mul]
      dsimp only [zeroAff] at hS
      rw [hS, hcard, Nat.cast_add, Nat.cast_one]
      congr 1
      set F := Finset.univ.filter (fun j : Fin n ↦ j ≤ i)
      induction F using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, PiLp.add_apply, ih, Finset.sum_cons]
    · intro k _ hk; have hne : k.val ≠ d₀ := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro hd; exact absurd (Finset.mem_univ _) hd

/-- Quadratic attention layer recovering `d_i ∈ {0, ..., n - 1}` from `z_i = d_i / (i + 1)`
(`main.tex:721-730`): on `ℝ^(d₀ + 2)` where `0 ↦ i`, `1 ↦ 1/(i+1)`, `5 ↦ i^2`, `d₀ ↦ b_i`,
`d₀ + 1 ↦ z_i`, preserves `0..d₀-1`, puts `b_i + d_i` at `d₀`, and `d_i` at `d₀ + 1`. -/
noncomputable def recoverDLayerAHAT {d₀ : ℕ} : AHATLayer (d₀ + 2) (d₀ + 2) :=
  let A : EuclideanSpace ℝ (Fin (d₀ + 2)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 2)) :=
    mkAffineMap
      (fun r k ↦
        if r.val = 0 ∧ k.val = d₀ + 1 then 2
        else if r.val = 1 ∧ k.val = 1 then -1
        else 0)
      (fun _ ↦ 0)
  let B : EuclideanSpace ℝ (Fin (d₀ + 2)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 2)) :=
    mkAffineMap
      (fun r k ↦
        if r.val = 0 ∧ k.val = 0 then 1
        else if r.val = 1 ∧ k.val = 5 then 1
        else 0)
      (fun _ ↦ 0)
  let C : (EuclideanSpace ℝ (Fin (d₀ + 2)) × EuclideanSpace ℝ (Fin (d₀ + 2))) →ᵃ[ℝ]
      EuclideanSpace ℝ (Fin (d₀ + 2)) :=
    mkPairAffineMap
      (fun r k ↦
        if r.val < d₀ ∧ k = r then 1
        else if r.val = d₀ ∧ k.val = d₀ then 1
        else 0)
      (fun r k ↦
        if r.val = d₀ ∧ k.val = 0 then 1
        else if r.val = d₀ + 1 ∧ k.val = 0 then 1
        else 0)
      (fun _ ↦ 0)
  .standard false A B C

/-- Evaluation specification of `recoverDLayerAHAT`. -/
theorem eval_recoverDLayerAHAT {d₀ n : ℕ} (hd₀ : 6 ≤ d₀)
    (v : Fin n → EuclideanSpace ℝ (Fin (d₀ + 2)))
    (hpos : ∀ j : Fin n, v j ⟨0, by omega⟩ = (j.val : ℝ))
    (hinv : ∀ j : Fin n, v j ⟨1, by omega⟩ = 1 / ((j.val : ℝ) + 1))
    (hsq : ∀ j : Fin n, v j ⟨5, by omega⟩ = (j.val : ℝ) ^ 2)
    (i : Fin n) (di : Fin n)
    (hz : v i ⟨d₀ + 1, by omega⟩ = (di.val : ℝ) / ((i.val : ℝ) + 1)) :
    eTake (d := d₀) (r := 2) (recoverDLayerAHAT.eval v i) = eTake (d := d₀) (r := 2) (v i) ∧
    recoverDLayerAHAT.eval v i ⟨d₀, by omega⟩ = v i ⟨d₀, by omega⟩ + (di.val : ℝ) ∧
    recoverDLayerAHAT.eval v i ⟨d₀ + 1, by omega⟩ = (di.val : ℝ) := by
  let A : EuclideanSpace ℝ (Fin (d₀ + 2)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 2)) :=
    mkAffineMap
      (fun r k ↦
        if r.val = 0 ∧ k.val = d₀ + 1 then 2
        else if r.val = 1 ∧ k.val = 1 then -1
        else 0)
      (fun _ ↦ 0)
  let B : EuclideanSpace ℝ (Fin (d₀ + 2)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 2)) :=
    mkAffineMap
      (fun r k ↦
        if r.val = 0 ∧ k.val = 0 then 1
        else if r.val = 1 ∧ k.val = 5 then 1
        else 0)
      (fun _ ↦ 0)
  have hscore : ∀ j : Fin n, inner ℝ (A (v i)) (B (v j)) =
      (((di.val : ℝ) ^ 2 - ((di.val : ℝ) - (j.val : ℝ)) ^ 2) / ((i.val : ℝ) + 1)) := by
    intro j
    rw [inner_eq_sum]
    have hA : ∀ r : Fin (d₀ + 2), A (v i) r =
        if r.val = 0 then 2 * v i ⟨d₀ + 1, by omega⟩
        else if r.val = 1 then -v i ⟨1, by omega⟩
        else 0 := by
      intro r
      simp only [A, mkAffineMap_apply, add_zero]
      by_cases h0 : r.val = 0
      · simp only [h0, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (⟨d₀ + 1, by omega⟩ : Fin (d₀ + 2))]
        · simp
        · intro k _ hk; have hne : k.val ≠ d₀ + 1 := fun h ↦ hk (Fin.ext h); simp [hne]
        · intro hd; exact absurd (Finset.mem_univ _) hd
      · by_cases h1 : r.val = 1
        · simp only [h1, true_and, show (1 : ℕ) ≠ 0 by omega, false_and, ↓reduceIte]
          rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (d₀ + 2))]
          · simp
          · intro k _ hk; have hne : k.val ≠ 1 := fun h ↦ hk (Fin.ext h); simp [hne]
          · intro h1'; exact absurd (Finset.mem_univ _) h1'
        · simp [h0, h1]
    have hB : ∀ r : Fin (d₀ + 2), B (v j) r =
        if r.val = 0 then (j.val : ℝ)
        else if r.val = 1 then (j.val : ℝ) ^ 2
        else 0 := by
      intro r
      simp only [B, mkAffineMap_apply, add_zero]
      by_cases h0 : r.val = 0
      · simp only [h0, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (d₀ + 2))]
        · simp only [↓reduceIte, one_mul]; exact hpos j
        · intro k _ hk; have hne : k.val ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hne]
        · intro h0'; exact absurd (Finset.mem_univ _) h0'
      · by_cases h1 : r.val = 1
        · simp only [h1, true_and, show (1 : ℕ) ≠ 0 by omega, false_and, ↓reduceIte]
          rw [Finset.sum_eq_single (⟨5, by omega⟩ : Fin (d₀ + 2))]
          · simp only [↓reduceIte, one_mul]; exact hsq j
          · intro k _ hk; have hne : k.val ≠ 5 := fun h ↦ hk (Fin.ext h); simp [hne]
          · intro h5; exact absurd (Finset.mem_univ _) h5
        · simp [h0, h1]
    let r0 : Fin (d₀ + 2) := ⟨0, by omega⟩
    let r1 : Fin (d₀ + 2) := ⟨1, by omega⟩
    have hsum : (∑ r : Fin (d₀ + 2), A (v i) r * B (v j) r) =
        A (v i) r0 * B (v j) r0 + A (v i) r1 * B (v j) r1 := by
      rw [← Finset.sum_subset (s₁ := {r0, r1}) (Finset.subset_univ _)]
      · have h01 : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
        rw [Finset.sum_pair h01]
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have h0 : r.val ≠ 0 := fun h ↦ hr.1 (Fin.ext h)
        have h1 : r.val ≠ 1 := fun h ↦ hr.2 (Fin.ext h)
        simp [hA r, h0, h1]
    rw [hsum, hA r0, hB r0, hA r1, hB r1]
    simp only [r0, r1, ↓reduceIte, one_ne_zero, hz, hinv i]
    ring
  have hev : recoverDLayerAHAT.eval v i =
      mkPairAffineMap
        (fun r k : Fin (d₀ + 2) ↦
          if r.val < d₀ ∧ k = r then 1
          else if r.val = d₀ ∧ k.val = d₀ then 1
          else 0)
        (fun r k : Fin (d₀ + 2) ↦
          if r.val = d₀ ∧ k.val = 0 then 1
          else if r.val = d₀ + 1 ∧ k.val = 0 then 1
          else 0)
        (fun _ ↦ 0) (v i, v di) := by
    rw [recoverDLayerAHAT, AHATLayer.eval_standard_singleton _ _ _ v i di]
    intro j hj
    rw [hscore j, hscore di]
    have hpos_den : (0 : ℝ) < (i.val : ℝ) + 1 := by positivity
    have hneR : (di.val : ℝ) - (j.val : ℝ) ≠ 0 := by
      intro h
      have hcast : (di.val : ℝ) = (j.val : ℝ) := sub_eq_zero.mp h
      exact hj (Fin.ext (Nat.cast_injective hcast).symm)
    have hsq_pos : 0 < ((di.val : ℝ) - (j.val : ℝ)) ^ 2 := sq_pos_of_ne_zero hneR
    rw [sub_self, zero_pow two_ne_zero, sub_zero]
    exact div_lt_div_of_pos_right (by linarith) hpos_den
  refine ⟨?_, ?_, ?_⟩
  · apply eVec_ext
    intro a
    rw [eTake_apply, hev, mkPairAffineMap_apply]
    simp only [Fin.val_castAdd, a.isLt, true_and, show a.val ≠ d₀ by omega,
      show a.val ≠ d₀ + 1 by omega, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero,
      add_zero]
    rw [Finset.sum_eq_single (Fin.castAdd 2 a)]
    · simp [eTake_apply]
    · intro k _ hk; simp [hk]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  · rw [hev, mkPairAffineMap_apply]
    simp only [lt_irrefl, false_and, ↓reduceIte, true_and, show d₀ ≠ d₀ + 1 by omega, add_zero]
    rw [Finset.sum_eq_single (⟨d₀, by omega⟩ : Fin (d₀ + 2)),
      Finset.sum_eq_single (⟨0, by omega⟩ : Fin (d₀ + 2))]
    · simp only [↓reduceIte, one_mul]; rw [hpos di]
    · intro k _ hk; have hne : k.val ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro h0; exact absurd (Finset.mem_univ _) h0
    · intro k _ hk; have hne : k.val ≠ d₀ := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro hd; exact absurd (Finset.mem_univ _) hd
  · rw [hev, mkPairAffineMap_apply]
    simp only [show ¬ d₀ + 1 < d₀ by omega, show d₀ + 1 ≠ d₀ by omega, false_and, ↓reduceIte,
      zero_mul, Finset.sum_const_zero, zero_add, true_and, add_zero]
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (d₀ + 2))]
    · simp only [↓reduceIte, one_mul]; exact hpos di
    · intro k _ hk; have hne : k.val ≠ 0 := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro h0; exact absurd (Finset.mem_univ _) h0

/-- Full counting-term AHAT (`main.tex:707-736`): given base coords `0..d₀-1` (with `0 ↦ i`,
`1 ↦ 1/(i+1)`, `5 ↦ i^2`) and binary indicator `b_i = 𝕀{P i}` at coord `d₀`, preserves `0..d₀-1`,
writes `←#P(i)` at coord `d₀`, and writes `→#P(i)` at coord `d₀ + 1`. -/
noncomputable def countBothAHAT {d₀ : ℕ} (hd₀ : 6 ≤ d₀) : AHAT (d₀ + 1) (d₀ + 2) :=
  let step1 : AHAT (d₀ + 1) (d₀ + 2) := .cons prefixAvgLayerAHAT .nil
  let step2 : AHAT (d₀ + 2) (d₀ + 3) :=
    applyGadgetAHAT ![⟨d₀, by omega⟩, ⟨1, by omega⟩] minTwoAHAT
  let subZ : EuclideanSpace ℝ (Fin (d₀ + 3)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 2)) :=
    mkAffineMap
      (fun r k ↦
        if r.val < d₀ + 1 ∧ k.val = r.val then 1
        else if r.val = d₀ + 1 ∧ k.val = d₀ + 1 then 1
        else if r.val = d₀ + 1 ∧ k.val = d₀ + 2 then -1
        else 0)
      (fun _ ↦ 0)
  let step4 : AHAT (d₀ + 2) (d₀ + 2) := .cons recoverDLayerAHAT .nil
  let step5 : AHAT (d₀ + 2) (d₀ + 3) :=
    applyGadgetAHAT ![⟨d₀, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] getLastValAHAT
  let finish : EuclideanSpace ℝ (Fin (d₀ + 3)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 2)) :=
    mkAffineMap
      (fun r k ↦
        if r.val < d₀ + 1 ∧ k.val = r.val then 1
        else if r.val = d₀ + 1 ∧ k.val = d₀ + 2 then 1
        else if r.val = d₀ + 1 ∧ k.val = d₀ + 1 then -1
        else 0)
      (fun _ ↦ 0)
  step1.comp (step2.comp ((AHAT.ofAffine subZ).comp
    (step4.comp (step5.comp (AHAT.ofAffine finish)))))

/-- Evaluation specification of `countBothAHAT`. -/
theorem eval_countBothAHAT {d₀ n : ℕ} (hd₀ : 6 ≤ d₀) (hn : 0 < n)
    (v : Fin n → EuclideanSpace ℝ (Fin (d₀ + 1))) (P : Fin n → Prop) [DecidablePred P]
    (hpos : ∀ j : Fin n, v j ⟨0, by omega⟩ = (j.val : ℝ))
    (hinv : ∀ j : Fin n, v j ⟨1, by omega⟩ = 1 / ((j.val : ℝ) + 1))
    (hsq : ∀ j : Fin n, v j ⟨5, by omega⟩ = (j.val : ℝ) ^ 2)
    (hb : ∀ j : Fin n, v j ⟨d₀, Nat.lt_succ_self d₀⟩ = if P j then 1 else 0) (i : Fin n) :
    eTake (d := d₀) (r := 2) ((countBothAHAT hd₀).eval v i) = eTake (d := d₀) (r := 1) (v i) ∧
    (countBothAHAT hd₀).eval v i ⟨d₀, by omega⟩ = ((countLeftFin P i).val : ℝ) ∧
    (countBothAHAT hd₀).eval v i ⟨d₀ + 1, by omega⟩ = ((countRightFin P i).val : ℝ) := by
  let v1 := (AHAT.cons (prefixAvgLayerAHAT (d₀ := d₀)) .nil).eval v
  let v2 := (applyGadgetAHAT ![⟨d₀, by omega⟩, ⟨1, by omega⟩] minTwoAHAT).eval v1
  let subZ : EuclideanSpace ℝ (Fin (d₀ + 3)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 2)) :=
    mkAffineMap
      (fun r k ↦
        if r.val < d₀ + 1 ∧ k.val = r.val then 1
        else if r.val = d₀ + 1 ∧ k.val = d₀ + 1 then 1
        else if r.val = d₀ + 1 ∧ k.val = d₀ + 2 then -1
        else 0)
      (fun _ ↦ 0)
  let v3 := (AHAT.ofAffine subZ).eval v2
  let v4 := (AHAT.cons (recoverDLayerAHAT (d₀ := d₀)) .nil).eval v3
  let v5 := (applyGadgetAHAT ![⟨d₀, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩] getLastValAHAT).eval v4
  let finish : EuclideanSpace ℝ (Fin (d₀ + 3)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d₀ + 2)) :=
    mkAffineMap
      (fun r k ↦
        if r.val < d₀ + 1 ∧ k.val = r.val then 1
        else if r.val = d₀ + 1 ∧ k.val = d₀ + 2 then 1
        else if r.val = d₀ + 1 ∧ k.val = d₀ + 1 then -1
        else 0)
      (fun _ ↦ 0)
  have hcnt_sum : ∀ j : Fin n,
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≤ j), if P k then (1 : ℝ) else 0) =
        ((countLeftFin P j).val : ℝ) := by
    intro j
    rw [countLeftFin_val, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one, Finset.filter_filter]
  have hv1_take : ∀ j, eTake (d := d₀ + 1) (r := 1) (v1 j) = v j := fun j ↦ by
    simpa [v1] using (eval_prefixAvgLayerAHAT v j).1
  have hv1_last : ∀ j : Fin n, v1 j ⟨d₀ + 1, Nat.lt_succ_self _⟩ =
      ((countLeftFin P j).val : ℝ) / ((j.val : ℝ) + 1) := by
    intro j
    have h := (eval_prefixAvgLayerAHAT v j).2
    simp only [v1, AHAT.eval_cons, AHAT.eval_nil]
    rw [h]
    have hs : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k ≤ j),
        v k ⟨d₀, Nat.lt_succ_self d₀⟩) = ((countLeftFin P j).val : ℝ) := by
      rw [← hcnt_sum j]
      exact Finset.sum_congr rfl fun k _ ↦ hb k
    rw [hs, div_eq_inv_mul]
  have hv2_take : ∀ j, eTake (d := d₀ + 2) (r := 1) (v2 j) = v1 j :=
    fun j ↦ (eval_applyGadgetAHAT _ _ v1 j).1
  have hv2_last : ∀ j : Fin n, v2 j ⟨d₀ + 2, Nat.lt_succ_self _⟩ =
      (if P j then (1 : ℝ) else 0) / ((j.val : ℝ) + 1) := by
    intro j
    rw [(eval_applyGadgetAHAT _ _ v1 j).2, eval_minTwoAHAT]
    have hc0 : v1 j ⟨d₀, by omega⟩ = if P j then 1 else 0 :=
      (eTake_coord (hv1_take j) d₀ (Nat.lt_succ_self d₀)).trans (hb j)
    have hc1 : v1 j ⟨1, by omega⟩ = 1 / ((j.val : ℝ) + 1) :=
      (eTake_coord (hv1_take j) 1 (by omega)).trans (hinv j)
    simp only [eVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hc0, hc1]
    have hpos_j : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
    have hle1 : 1 / ((j.val : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hpos_j]; linarith [Nat.cast_nonneg (α := ℝ) j.val]
    split_ifs
    · exact min_eq_right hle1
    · rw [zero_div]; exact min_eq_left (by positivity)
  let dFin : Fin n → Fin n := fun j ↦
    ⟨(Finset.univ.filter fun k : Fin n ↦ k < j ∧ P k).card, by
      have hsub : Finset.univ.filter (fun k : Fin n ↦ k < j ∧ P k) ⊆
          Finset.univ.filter (fun k : Fin n ↦ k < j) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk.1
      have hlt : (Finset.univ.filter fun k : Fin n ↦ k < j).card = j.val := by
        have heq : Finset.univ.filter (fun k : Fin n ↦ k < j) = Finset.Iio j := by ext k; simp
        rw [heq, Fin.card_Iio]
      exact (Finset.card_le_card hsub).trans_lt (hlt.symm ▸ j.isLt)⟩
  have hleft_split : ∀ j : Fin n,
      (countLeftFin P j).val = (dFin j).val + if P j then 1 else 0 := by
    intro j
    rw [countLeftFin_val]
    have hdisj : Disjoint (Finset.univ.filter fun k : Fin n ↦ k < j ∧ P k)
        (Finset.univ.filter fun k : Fin n ↦ k = j ∧ P k) := by
      rw [Finset.disjoint_filter]
      intro k _ h1 h2; exact ne_of_lt h1.1 h2.1
    have hunion : (Finset.univ.filter fun k : Fin n ↦ k ≤ j ∧ P k) =
        (Finset.univ.filter fun k : Fin n ↦ k < j ∧ P k) ∪
        (Finset.univ.filter fun k : Fin n ↦ k = j ∧ P k) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨hle, hP⟩
        rcases lt_or_eq_of_le hle with hlt | rfl
        · exact Or.inl ⟨hlt, hP⟩
        · exact Or.inr ⟨rfl, hP⟩
      · rintro (⟨hlt, hP⟩ | ⟨rfl, hP⟩)
        · exact ⟨le_of_lt hlt, hP⟩
        · exact ⟨le_rfl, hP⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    congr 1
    by_cases hPj : P j
    · have hsing : (Finset.univ.filter fun k : Fin n ↦ k = j ∧ P k) = {j} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨And.left, fun hk ↦ ⟨hk, hk ▸ hPj⟩⟩
      simp [hsing, hPj]
    · have hemp : (Finset.univ.filter fun k : Fin n ↦ k = j ∧ P k) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; rintro rfl; exact hPj
      simp [hemp, hPj]
  have hv3_take : ∀ j, eTake (d := d₀ + 1) (r := 1) (v3 j) = v j := by
    intro j
    apply eVec_ext
    intro a
    simp only [v3, AHAT.eval_ofAffine, eTake_apply, subZ, mkAffineMap_apply, Fin.val_castAdd,
      a.isLt, true_and, show a.val ≠ d₀ + 1 by omega, false_and, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single (⟨a.val, by omega⟩ : Fin (d₀ + 3))]
    · simp only [↓reduceIte, one_mul]
      exact (eTake_coord (hv2_take j) a.val (by omega)).trans
        (eTake_coord (hv1_take j) a.val a.isLt)
    · intro k _ hk; have hne : k.val ≠ a.val := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  have hv3_last : ∀ j : Fin n, v3 j ⟨d₀ + 1, by omega⟩ =
      ((dFin j).val : ℝ) / ((j.val : ℝ) + 1) := by
    intro j
    simp only [v3, AHAT.eval_ofAffine, subZ, mkAffineMap_apply, lt_irrefl, false_and, ↓reduceIte,
      true_and, add_zero]
    let k1 : Fin (d₀ + 3) := ⟨d₀ + 1, by omega⟩
    let k2 : Fin (d₀ + 3) := ⟨d₀ + 2, by omega⟩
    have hne : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; dsimp [k1, k2] at this; omega
    have hsum : (∑ k : Fin (d₀ + 3),
        (if k.val = d₀ + 1 then (1 : ℝ) else if k.val = d₀ + 2 then -1 else 0) * v2 j k) =
        v2 j k1 - v2 j k2 := by
      rw [← Finset.sum_subset (s₁ := {k1, k2}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]; simp [k1, k2]; ring
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h1 : k.val ≠ d₀ + 1 := fun h ↦ hk.1 (Fin.ext h)
        have h2 : k.val ≠ d₀ + 2 := fun h ↦ hk.2 (Fin.ext h)
        simp [h1, h2]
    rw [hsum]
    have hk1 : v2 j k1 = v1 j ⟨d₀ + 1, Nat.lt_succ_self _⟩ :=
      eTake_coord (hv2_take j) (d₀ + 1) (Nat.lt_succ_self _)
    rw [hk1, hv1_last j, hv2_last j, hleft_split j, Nat.cast_add]
    split_ifs <;> simp; ring
  have hv3_pos : ∀ j, v3 j ⟨0, by omega⟩ = (j.val : ℝ) :=
    fun j ↦ (eTake_coord (hv3_take j) 0 (by omega)).trans (hpos j)
  have hv3_inv : ∀ j, v3 j ⟨1, by omega⟩ = 1 / ((j.val : ℝ) + 1) :=
    fun j ↦ (eTake_coord (hv3_take j) 1 (by omega)).trans (hinv j)
  have hv3_sq : ∀ j, v3 j ⟨5, by omega⟩ = (j.val : ℝ) ^ 2 :=
    fun j ↦ (eTake_coord (hv3_take j) 5 (by omega)).trans (hsq j)
  have hv3_b : ∀ j, v3 j ⟨d₀, by omega⟩ = if P j then 1 else 0 :=
    fun j ↦ (eTake_coord (hv3_take j) d₀ (Nat.lt_succ_self d₀)).trans (hb j)
  have hv4_spec : ∀ j : Fin n,
      eTake (d := d₀) (r := 2) (v4 j) = eTake (d := d₀) (r := 1) (v j) ∧
      v4 j ⟨d₀, by omega⟩ = ((countLeftFin P j).val : ℝ) ∧
      v4 j ⟨d₀ + 1, by omega⟩ = ((dFin j).val : ℝ) := by
    intro j
    obtain ⟨h4a, h4b, h4c⟩ := eval_recoverDLayerAHAT hd₀ v3 hv3_pos hv3_inv hv3_sq j (dFin j)
      (hv3_last j)
    refine ⟨?_, ?_, ?_⟩
    · apply eVec_ext
      intro a
      have ha : v4 j ⟨a.val, by omega⟩ = v3 j ⟨a.val, by omega⟩ := by
        simp only [v4, AHAT.eval_cons, AHAT.eval_nil]
        have h := eTake_coord h4a a.val a.isLt
        rw [eTake_apply] at h
        exact h
      rw [eTake_apply, eTake_apply]
      exact ha.trans (eTake_coord (hv3_take j) a.val (by omega))
    · simp only [v4, AHAT.eval_cons, AHAT.eval_nil]
      rw [h4b, hv3_b j, hleft_split j, Nat.cast_add]
      split_ifs <;> simp; ring
    · simpa [v4] using h4c
  have hv5_take : eTake (d := d₀ + 2) (r := 1) (v5 i) = v4 i := (eval_applyGadgetAHAT _ _ v4 i).1
  have hv5_last : v5 i ⟨d₀ + 2, Nat.lt_succ_self _⟩ =
      ((countLeftFin P ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val : ℝ) := by
    rw [(eval_applyGadgetAHAT _ _ v4 i).2, eval_getLastValAHAT hn]
    · simp only [eVec_apply, Matrix.cons_val_zero]
      exact (hv4_spec ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).2.1
    · intro j
      simp only [eVec_apply, Matrix.cons_val_two]
      exact (eTake_coord (hv4_spec j).1 1 (by omega)).trans
        (by rw [eTake_apply]; exact hinv j)
  have htotal : (countLeftFin P ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).val =
      (dFin i).val + (countRightFin P i).val := by
    rw [countLeftFin_val, countRightFin_val]
    have hdisj : Disjoint (Finset.univ.filter fun k : Fin n ↦ k < i ∧ P k)
        (Finset.univ.filter fun k : Fin n ↦ i ≤ k ∧ P k) := by
      rw [Finset.disjoint_filter]
      intro k _ h1 h2; exact not_le_of_gt h1.1 h2.1
    have hunion : (Finset.univ.filter fun k : Fin n ↦
          k ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∧ P k) =
        (Finset.univ.filter fun k : Fin n ↦ k < i ∧ P k) ∪
        (Finset.univ.filter fun k : Fin n ↦ i ≤ k ∧ P k) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨_, hP⟩
        rcases lt_or_ge k i with hlt | hge
        · exact Or.inl ⟨hlt, hP⟩
        · exact Or.inr ⟨hge, hP⟩
      · rintro (⟨_, hP⟩ | ⟨_, hP⟩)
        · exact ⟨Fin.le_def.mpr (Nat.le_sub_one_of_lt k.isLt), hP⟩
        · exact ⟨Fin.le_def.mpr (Nat.le_sub_one_of_lt k.isLt), hP⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hfin_eq : (countBothAHAT hd₀).eval v i = finish (v5 i) := by
    simp only [countBothAHAT, AHAT.eval_comp, AHAT.eval_ofAffine, v5, v4, v3, v2, v1, subZ, finish]
  refine ⟨?_, ?_, ?_⟩
  · apply eVec_ext
    intro a
    rw [eTake_apply, eTake_apply, hfin_eq]
    simp only [finish, mkAffineMap_apply, Fin.val_castAdd, show a.val < d₀ + 1 by omega, true_and,
      show a.val ≠ d₀ + 1 by omega, false_and, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single (⟨a.val, by omega⟩ : Fin (d₀ + 3))]
    · simp only [↓reduceIte, one_mul]
      exact (eTake_coord hv5_take a.val (by omega)).trans
        ((eTake_coord (hv4_spec i).1 a.val a.isLt).trans (by rw [eTake_apply]))
    · intro k _ hk; have hne : k.val ≠ a.val := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro ha; exact absurd (Finset.mem_univ _) ha
  · rw [hfin_eq]
    simp only [finish, mkAffineMap_apply, show d₀ < d₀ + 1 by omega, true_and,
      show d₀ ≠ d₀ + 1 by omega, false_and, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single (⟨d₀, by omega⟩ : Fin (d₀ + 3))]
    · simp only [↓reduceIte, one_mul]
      exact (eTake_coord hv5_take d₀ (by omega)).trans (hv4_spec i).2.1
    · intro k _ hk; have hne : k.val ≠ d₀ := fun h ↦ hk (Fin.ext h); simp [hne]
    · intro hd; exact absurd (Finset.mem_univ _) hd
  · rw [hfin_eq]
    simp only [finish, mkAffineMap_apply, lt_irrefl, false_and, ↓reduceIte, true_and, add_zero]
    let k1 : Fin (d₀ + 3) := ⟨d₀ + 1, by omega⟩
    let k2 : Fin (d₀ + 3) := ⟨d₀ + 2, by omega⟩
    have hne : k1 ≠ k2 := by intro h; have := congrArg Fin.val h; dsimp [k1, k2] at this; omega
    have hsum : (∑ k : Fin (d₀ + 3),
        (if k.val = d₀ + 2 then (1 : ℝ) else if k.val = d₀ + 1 then -1 else 0) * v5 i k) =
        v5 i k2 - v5 i k1 := by
      rw [← Finset.sum_subset (s₁ := {k1, k2}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]; simp [k1, k2]; ring
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h1 : k.val ≠ d₀ + 1 := fun h ↦ hk.1 (Fin.ext h)
        have h2 : k.val ≠ d₀ + 2 := fun h ↦ hk.2 (Fin.ext h)
        simp [h1, h2]
    rw [hsum]
    have hk1 : v5 i k1 = ((dFin i).val : ℝ) :=
      (eTake_coord hv5_take (d₀ + 1) (Nat.lt_succ_self _)).trans (hv4_spec i).2.2
    rw [hk1, hv5_last, htotal, Nat.cast_add]
    ring

end Papers.arxiv_2310_03817
