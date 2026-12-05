module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Lingas, Mia Persson, "$(\min,+)$
   Matrix and Vector Products for Inputs Decomposable into Few Monotone Subsequences",
   arXiv:2309.01136, https://arxiv.org/abs/2309.01136, DOI:
   https://doi.org/10.1016/j.tcs.2025.115158. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_01136/README.md.
-/

public import Papers.arxiv_2309_01136.WitnessMatMul
public import Papers.arxiv_2309_01136.PatienceDecomp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: $(\min,+)$ Matrix Product Algorithms and Hardness (`arXiv:2309.01136`)

This module formalizes Section 3 of Lingas and Persson (`arXiv:2309.01136`):

* **Algorithm 1 & Theorem 1** (`\label{fig: algo1}`, `main.tex:446-566`):
  $(\min,+)$ matrix product for rows of `A` and columns of `B` decomposed into at most `m_a` and
  `m_b` all-non-decreasing or all-non-increasing subsequences, in $O(m_a m_b n^{2+\lambda})$ time
  (specifically $O(m_a m_b n^{2.569})$ using Fact 1).
* **Example 1** (`main.tex:569-602`): concrete $6 \times 6$ verification.
* **Algorithm 2 & Theorem 2** (`\label{fig: algo2}`, `main.tex:625-769`):
  $(\min,+)$ matrix product when one matrix has $\le c$ distinct values per row/column and the
  other is decomposed into $\le m$ monotone subsequences per column/row, in $O(mc n^{2+\lambda})$
  (specifically $O(mc n^{2.569})$) time.
* **Corollary 1** (`\label{cor: mm}`, `main.tex:778-792`): combining Theorem 2 with our proved
  Fact 4 (`greedyMonotoneDecompQ`) yields $O(m_2 c_a n^{2.569} \log n)$ and
  $O(m_1 c_b n^{2.569} \log n)$ time without pre-supplied monotone decompositions.
* **Remark 3** (`main.tex:800-809`): reduction of $(\min,+)$ matrix product with $\le c_a$ and
  $\le c_b$ distinct values per row/column to $c_a c_b$ Boolean matrix products in
  $O(c_a c_b n^\omega)$ time.
* **Theorem 3** (`main.tex:817-842`): exact hardness reduction showing that $(\min,+)$ matrix
  product with non-decreasing rows of `A` and non-increasing columns of `B` (or vice versa) is
  equally hard as the general $(\min,+)$ matrix product.
-/

public section

namespace Papers.arxiv_2309_01136

open Cslib Cslib.FreeM Cslib.Query
open scoped Matrix

/-! ### Generic `WithTop ℤ` Nested-Min Fold Lemmas -/

/-- Update entry `(i, j)` of `C` with `val` when `g i j = some val`. -/
def updateMatWithOption {n : ℕ} (g : Fin n → Fin n → Option ℤ)
    (C : Matrix (Fin n) (Fin n) (WithTop ℤ)) (i j : Fin n) : WithTop ℤ :=
  match g i j with
  | none => C i j
  | some x => min (C i j) (WithTop.some x)

/-- When `g i j = none`, `updateMatWithOption` leaves `C i j` unchanged. -/
@[simp]
theorem updateMatWithOption_of_none {n : ℕ} {g : Fin n → Fin n → Option ℤ}
    (C : Matrix (Fin n) (Fin n) (WithTop ℤ)) {i j : Fin n} (h : g i j = none) :
    updateMatWithOption g C i j = C i j := by
  simp [updateMatWithOption, h]

/-- When `g i j = some x`, `updateMatWithOption` updates `C i j` with `min (C i j) x`. -/
@[simp]
theorem updateMatWithOption_of_some {n : ℕ} {g : Fin n → Fin n → Option ℤ}
    (C : Matrix (Fin n) (Fin n) (WithTop ℤ)) {i j : Fin n} {x : ℤ} (h : g i j = some x) :
    updateMatWithOption g C i j = min (C i j) (WithTop.some x) := by
  simp [updateMatWithOption, h]

/-- Match characterization of `updateMatWithOption`. -/
theorem updateMatWithOption_eq_match {n : ℕ} (g : Fin n → Fin n → Option ℤ)
    (C : Matrix (Fin n) (Fin n) (WithTop ℤ)) (i j : Fin n) :
    updateMatWithOption g C i j =
      match g i j with | none => C i j | some x => min (C i j) (WithTop.some x) := by rfl

/-- Run one `(n × n)` update pass, charging one `tick` per entry. -/
def updateMatPassQ {Q : Type → Type} {n : ℕ} (tick : FreeM Q Unit)
    (g : Fin n → Fin n → Option ℤ) (C : Matrix (Fin n) (Fin n) (WithTop ℤ)) :
    FreeM Q (Matrix (Fin n) (Fin n) (WithTop ℤ)) :=
  tabulateMatrix n fun i j => do
    tick
    pure (updateMatWithOption g C i j)

private theorem eval_updateMatPassQ {Q : Type → Type} {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    (g : Fin n → Fin n → Option ℤ) (C : Matrix (Fin n) (Fin n) (WithTop ℤ)) :
    (updateMatPassQ tick g C).eval oracle = Matrix.of (updateMatWithOption g C) := by
  simp [updateMatPassQ, eval_tabulateMatrix]

private theorem cost_updateMatPassQ_le {Q : Type → Type} {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct : ℝ} (htick : tick.cost oracle weight ≤ ct)
    (g : Fin n → Fin n → Option ℤ) (C : Matrix (Fin n) (Fin n) (WithTop ℤ)) :
    (updateMatPassQ tick g C).cost oracle weight ≤ (n : ℝ) ^ 2 * ct := by
  simp only [updateMatPassQ, cost_tabulateMatrix]
  have h1 : ∀ i j : Fin n,
      (do tick; pure (updateMatWithOption g C i j)).cost oracle weight ≤ ct := fun _ _ => by
    simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
  calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ct :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = (n : ℝ) ^ 2 * ct := by simp [sq]; ring

private theorem foldFin2_update_apply {n m_a m_b : ℕ}
    (G : Fin m_a → Fin m_b → Fin n → Fin n → Option ℤ)
    (C₀ : Matrix (Fin n) (Fin n) (WithTop ℤ)) (i j : Fin n) :
    (foldFin m_a (fun o C₁ =>
      foldFin m_b (fun r C₂ => Matrix.of (updateMatWithOption (G o r) C₂)) C₁) C₀) i j =
    foldFin m_a (fun o v₁ => foldFin m_b (fun r v₂ =>
      match G o r i j with | none => v₂ | some x => min v₂ (WithTop.some x)) v₁) (C₀ i j) := by
  have h1 : ∀ (m : ℕ) (H : Fin m → Fin n → Fin n → Option ℤ)
      (C : Matrix (Fin n) (Fin n) (WithTop ℤ)),
      (foldFin m (fun r C₂ => Matrix.of (updateMatWithOption (H r) C₂)) C) i j =
      foldFin m (fun r v₂ =>
        match H r i j with | none => v₂ | some x => min v₂ (WithTop.some x)) (C i j) := by
    intro m
    induction m with
    | zero => intros; simp only [foldFin_zero]
    | succ m ih => intro H C; simp only [foldFin_succ]; rw [ih]; rfl
  induction m_a generalizing C₀ with
  | zero => simp only [foldFin_zero]
  | succ m_a ih =>
    simp only [foldFin_succ]
    rw [ih, h1]

private theorem foldFin2_mat_eq_of_bounds {n m_a m_b : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) ℤ) (G : Fin m_a → Fin m_b → Fin n → Fin n → Option ℤ)
    (i j : Fin n)
    (hupper : ∀ k, A i k + B k j = intMinPlusMatMul hn A B i j →
      ∃ o r x, G o r i j = some x ∧ x ≤ A i k + B k j)
    (hlower : ∀ o r x, G o r i j = some x → intMinPlusMatMul hn A B i j ≤ x) :
    foldFin m_a (fun o v₁ => foldFin m_b (fun r v₂ =>
      match G o r i j with | none => v₂ | some x => min v₂ (WithTop.some x)) v₁) ⊤ =
      WithTop.some (intMinPlusMatMul hn A B i j) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := exists_eq_intMinPlusMatMul hn A B i j
    obtain ⟨o, r, x, hg, hle⟩ := hupper k hk
    exact (foldFin2_min_le_of_some (fun o r => G o r i j) _ hg).trans
      (WithTop.coe_le_coe.mpr (hk ▸ hle))
  · refine le_foldFin2_min (fun o r => G o r i j) ⊤ _ le_top fun o r x hx => ?_
    exact WithTop.coe_le_coe.mpr (hlower o r x hx)

private theorem foldFin2_mat_eval_eq {n m_a m_b : ℕ} (hn : 0 < n)
    (A B : Matrix (Fin n) (Fin n) ℤ) (G : Fin m_a → Fin m_b → Fin n → Fin n → Option ℤ)
    {C : Matrix (Fin n) (Fin n) (WithTop ℤ)}
    (heval : C = foldFin m_a (fun o C₁ =>
      foldFin m_b (fun r C₂ => Matrix.of (updateMatWithOption (G o r) C₂)) C₁)
      (Matrix.of fun _ _ => ⊤))
    (hupper : ∀ i j k, A i k + B k j = intMinPlusMatMul hn A B i j →
      ∃ o r x, G o r i j = some x ∧ x ≤ A i k + B k j)
    (hlower : ∀ i j o r x, G o r i j = some x → intMinPlusMatMul hn A B i j ≤ x) :
    C = Matrix.of fun i j => WithTop.some (intMinPlusMatMul hn A B i j) := by
  ext i j
  rw [heval, Matrix.of_apply, foldFin2_update_apply, Matrix.of_apply]
  exact foldFin2_mat_eq_of_bounds hn A B G i j (hupper i j) (hlower i j)

/-! ### Algorithm 1 & Theorem 1 -/

private theorem matrix_of_charVec_rows {n m : ℕ} (D : Fin n → Fin m → Finset (Fin n))
    (o : Fin m) : (Matrix.of fun i k => charVec (D i o) k) = charMatrixRows D o := by
  ext i k; simp

private theorem matrix_of_charVec_cols {n m : ℕ} (D : Fin n → Fin m → Finset (Fin n))
    (r : Fin m) : (Matrix.of fun k j => charVec (D j r) k) = charMatrixCols D r := by
  ext k j; simp

/-- **Algorithm 1** (`\label{fig: algo1}`, `main.tex:446-512`): computes the $(\min,+)$ matrix
product of `A` and `B` from row decompositions `Da` (size `m_a`) and column decompositions `Db`
(size `m_b`) by building Boolean matrices `A^o`, `B^r`, running the extreme-witness Boolean
matrix product subroutine `extWit`, and updating entrywise minima. -/
def algo1 {Q : Type → Type} {n m_a m_b : ℕ} (tick : FreeM Q Unit)
    (extWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n))))
    (A B : Matrix (Fin n) (Fin n) ℤ)
    (Da : Fin n → Fin m_a → Finset (Fin n)) (Db : Fin n → Fin m_b → Finset (Fin n)) :
    FreeM Q (Matrix (Fin n) (Fin n) (WithTop ℤ)) := do
  let A_bool ← tabulate m_a fun o =>
    tabulateMatrix n fun i k => do tick; pure (charVec (Da i o) k)
  let B_bool ← tabulate m_b fun r =>
    tabulateMatrix n fun k j => do tick; pure (charVec (Db j r) k)
  foldFinM m_a
    (fun o C₁ =>
      foldFinM m_b
        (fun r C₂ => do
          let W ← extWit (A_bool o) (B_bool r)
          updateMatPassQ tick (fun i j => (W i j).map fun k => A i k + B k j) C₂)
        C₁)
    (Matrix.of fun _ _ => ⊤)

/-- **Theorem 1 (non-decreasing correctness)** (`\label{theo: mat}`, `main.tex:530-566`):
if all row subsequences of `A` and column subsequences of `B` are non-decreasing and `extWit`
computes minimum witnesses, then `algo1` outputs the exact $(\min,+)$ matrix product. -/
theorem eval_algo1_nondecr {Q : Type → Type} {n m_a m_b : ℕ} (hn : 0 < n)
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {extWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n)))}
    (hext : ∀ X Y, IsMinMatWitnessMatrix X Y ((extWit X Y).eval oracle))
    (A B : Matrix (Fin n) (Fin n) ℤ)
    {Da : Fin n → Fin m_a → Finset (Fin n)} {Db : Fin n → Fin m_b → Finset (Fin n)}
    (hDa : ∀ i, IsNonDecrDecomp (fun k => A i k) (Da i))
    (hDb : ∀ j, IsNonDecrDecomp (fun k => B k j) (Db j)) :
    (algo1 tick extWit A B Da Db).eval oracle =
      Matrix.of fun i j => WithTop.some (intMinPlusMatMul hn A B i j) := by
  let W : Fin m_a → Fin m_b → Matrix (Fin n) (Fin n) (Option (Fin n)) :=
    fun o r => (extWit (charMatrixRows Da o) (charMatrixCols Db r)).eval oracle
  let G : Fin m_a → Fin m_b → Fin n → Fin n → Option ℤ :=
    fun o r i j => (W o r i j).map fun k => A i k + B k j
  have heval : (algo1 tick extWit A B Da Db).eval oracle =
      foldFin m_a (fun o C₁ =>
        foldFin m_b (fun r C₂ => Matrix.of (updateMatWithOption (G o r) C₂)) C₁)
        (Matrix.of fun _ _ => ⊤) := by
    simp only [algo1, FreeM.eval_bind, eval_tabulate, eval_tabulateMatrix, FreeM.eval_pure]
    exact eval_foldFinM oracle m_a _ _ (fun o C₁ =>
      eval_foldFinM oracle m_b _ _ (fun r C₂ => by
        simp [FreeM.eval_bind, eval_updateMatPassQ, matrix_of_charVec_rows,
          matrix_of_charVec_cols, G, W]) C₁) _
  refine foldFin2_mat_eval_eq hn A B G heval (fun i j k _ => ?_) (fun i j o r x hx => ?_)
  · obtain ⟨o, hko⟩ := (hDa i).1 k
    obtain ⟨r, hkr⟩ := (hDb j).1 k
    have hwit : IsMatWitness (charMatrixRows Da o) (charMatrixCols Db r) i j k :=
      (isMatWitness_charMatrix_iff Da Db o r i j k).mpr ⟨hko, hkr⟩
    obtain ⟨k₀, hk₀_eq, hk₀_min⟩ := (hext _ _).some_of_witness hwit
    have hk₀_m : IsMinMatWitness (Matrix.of fun _ c => charVec (Da i o) c)
        (Matrix.of fun r' _ => charVec (Db j r) r') i j k₀ :=
      ⟨(isMatWitness_charMatrix_single_iff Da Db o r i j k₀).mpr hk₀_min.1,
        fun k' hk' => hk₀_min.2 k'
          ((isMatWitness_charMatrix_single_iff Da Db o r i j k').mp hk')⟩
    refine ⟨o, r, A i k₀ + B k₀ j, by simp [G, W, hk₀_eq],
      remark1_nondecr A B i j ((hDa i).2 o) ((hDb j).2 r) hk₀_m k hko hkr⟩
  · simp only [G, Option.map_eq_some_iff] at hx
    obtain ⟨k, _, rfl⟩ := hx
    exact intMinPlusMatMul_le hn A B i j k

/-- **Theorem 1 (non-increasing correctness)** (`\label{theo: mat}`, `main.tex:530-566`):
if all row subsequences of `A` and column subsequences of `B` are non-increasing and `extWit`
computes maximum witnesses, then `algo1` outputs the exact $(\min,+)$ matrix product. -/
theorem eval_algo1_nonincr {Q : Type → Type} {n m_a m_b : ℕ} (hn : 0 < n)
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {extWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n)))}
    (hext : ∀ X Y, IsMaxMatWitnessMatrix X Y ((extWit X Y).eval oracle))
    (A B : Matrix (Fin n) (Fin n) ℤ)
    {Da : Fin n → Fin m_a → Finset (Fin n)} {Db : Fin n → Fin m_b → Finset (Fin n)}
    (hDa : ∀ i, IsNonIncrDecomp (fun k => A i k) (Da i))
    (hDb : ∀ j, IsNonIncrDecomp (fun k => B k j) (Db j)) :
    (algo1 tick extWit A B Da Db).eval oracle =
      Matrix.of fun i j => WithTop.some (intMinPlusMatMul hn A B i j) := by
  let W : Fin m_a → Fin m_b → Matrix (Fin n) (Fin n) (Option (Fin n)) :=
    fun o r => (extWit (charMatrixRows Da o) (charMatrixCols Db r)).eval oracle
  let G : Fin m_a → Fin m_b → Fin n → Fin n → Option ℤ :=
    fun o r i j => (W o r i j).map fun k => A i k + B k j
  have heval : (algo1 tick extWit A B Da Db).eval oracle =
      foldFin m_a (fun o C₁ =>
        foldFin m_b (fun r C₂ => Matrix.of (updateMatWithOption (G o r) C₂)) C₁)
        (Matrix.of fun _ _ => ⊤) := by
    simp only [algo1, FreeM.eval_bind, eval_tabulate, eval_tabulateMatrix, FreeM.eval_pure]
    exact eval_foldFinM oracle m_a _ _ (fun o C₁ =>
      eval_foldFinM oracle m_b _ _ (fun r C₂ => by
        simp [FreeM.eval_bind, eval_updateMatPassQ, matrix_of_charVec_rows,
          matrix_of_charVec_cols, G, W]) C₁) _
  refine foldFin2_mat_eval_eq hn A B G heval (fun i j k _ => ?_) (fun i j o r x hx => ?_)
  · obtain ⟨o, hko⟩ := (hDa i).1 k
    obtain ⟨r, hkr⟩ := (hDb j).1 k
    have hwit : IsMatWitness (charMatrixRows Da o) (charMatrixCols Db r) i j k :=
      (isMatWitness_charMatrix_iff Da Db o r i j k).mpr ⟨hko, hkr⟩
    obtain ⟨k₀, hk₀_eq, hk₀_max⟩ := (hext _ _).some_of_witness hwit
    have hk₀_m : IsMaxMatWitness (Matrix.of fun _ c => charVec (Da i o) c)
        (Matrix.of fun r' _ => charVec (Db j r) r') i j k₀ :=
      ⟨(isMatWitness_charMatrix_single_iff Da Db o r i j k₀).mpr hk₀_max.1,
        fun k' hk' => hk₀_max.2 k'
          ((isMatWitness_charMatrix_single_iff Da Db o r i j k').mp hk')⟩
    refine ⟨o, r, A i k₀ + B k₀ j, by simp [G, W, hk₀_eq],
      remark1_nonincr A B i j ((hDa i).2 o) ((hDb j).2 r) hk₀_m k hko hkr⟩
  · simp only [G, Option.map_eq_some_iff] at hx
    obtain ⟨k, _, rfl⟩ := hx
    exact intMinPlusMatMul_le hn A B i j k

/-- **Theorem 1 (exact cost bound)**: `algo1` invokes `extWit` at most
`m_a * m_b` times and executes at most `(m_a + m_b + m_a * m_b) * n²` elementary ticks. -/
theorem cost_algo1_le {Q : Type → Type} {n m_a m_b : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct τ : ℝ} (htick : tick.cost oracle weight ≤ ct)
    {extWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n)))}
    (hext : ∀ X Y, (extWit X Y).cost oracle weight ≤ τ)
    (A B : Matrix (Fin n) (Fin n) ℤ)
    (Da : Fin n → Fin m_a → Finset (Fin n)) (Db : Fin n → Fin m_b → Finset (Fin n)) :
    (algo1 tick extWit A B Da Db).cost oracle weight ≤
      (m_a : ℝ) * (m_b : ℝ) * τ +
        ((m_a : ℝ) + (m_b : ℝ) + (m_a : ℝ) * (m_b : ℝ)) * (n : ℝ) ^ 2 * ct := by
  rw [algo1, FreeM.cost_bind, FreeM.cost_bind]
  simp only [cost_tabulate, cost_tabulateMatrix]
  have hA : ∑ _o : Fin m_a, ∑ _i : Fin n, ∑ _k : Fin n,
      (do tick; pure (charVec (Da _i _o) _k)).cost oracle weight ≤
        (m_a : ℝ) * (n : ℝ) ^ 2 * ct := by
    calc _ ≤ ∑ _o : Fin m_a, ∑ _i : Fin n, ∑ _k : Fin n, ct :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => by simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
      _ = (m_a : ℝ) * (n : ℝ) ^ 2 * ct := by simp [sq]; ring
  have hB : ∑ _r : Fin m_b, ∑ _k : Fin n, ∑ _j : Fin n,
      (do tick; pure (charVec (Db _j _r) _k)).cost oracle weight ≤
        (m_b : ℝ) * (n : ℝ) ^ 2 * ct := by
    calc _ ≤ ∑ _r : Fin m_b, ∑ _k : Fin n, ∑ _j : Fin n, ct :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => by simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
      _ = (m_b : ℝ) * (n : ℝ) ^ 2 * ct := by simp [sq]; ring
  let Ab := (tabulate m_a fun o =>
    tabulateMatrix n fun i k => do tick; pure (charVec (Da i o) k)).eval oracle
  let Bb := (tabulate m_b fun r =>
    tabulateMatrix n fun k j => do tick; pure (charVec (Db j r) k)).eval oracle
  let finner (o : Fin m_a) : Fin m_b → Matrix (Fin n) (Fin n) (WithTop ℤ) →
      FreeM Q (Matrix (Fin n) (Fin n) (WithTop ℤ)) :=
    fun r C₂ => do
      let W ← extWit (Ab o) (Bb r)
      updateMatPassQ tick (fun i j => (W i j).map fun k => A i k + B k j) C₂
  let fouter : Fin m_a → Matrix (Fin n) (Fin n) (WithTop ℤ) →
      FreeM Q (Matrix (Fin n) (Fin n) (WithTop ℤ)) :=
    fun o C₁ => foldFinM m_b (finner o) C₁
  have hfold : (foldFinM m_a fouter (Matrix.of fun _ _ => ⊤)).cost oracle weight ≤
      (m_a : ℝ) * ((m_b : ℝ) * (τ + (n : ℝ) ^ 2 * ct)) := by
    have h := cost_foldFinM_le oracle weight m_a fouter ((m_b : ℝ) * (τ + (n : ℝ) ^ 2 * ct))
      (fun o C₁ => by
        have hinner := cost_foldFinM_le oracle weight m_b (finner o) (τ + (n : ℝ) ^ 2 * ct)
          (fun r C₂ => by
            dsimp only [finner]
            rw [FreeM.cost_bind]
            exact add_le_add (hext (Ab o) (Bb r))
              (cost_updateMatPassQ_le oracle weight tick htick _ C₂)) C₁
        simpa only [nsmul_eq_mul] using hinner) (Matrix.of fun _ _ => ⊤)
    simpa only [nsmul_eq_mul] using h
  linarith

/-- **Theorem 1 (asymptotic $O(m_a m_b n^{2+\lambda})$ bound, e.g. $O(m_a m_b n^{2.569})$)**
(`\label{theo: mat}`, `main.tex:530-539`): when `extWit` costs at most `c * n^(2 + λ)` (`λ ≥ 0`)
and `1 ≤ m_a, m_b, n`, `algo1` runs in `(c + 3 * ct) * m_a * m_b * n^(2 + λ)` total operations. -/
theorem cost_algo1_le_rpow {Q : Type → Type} {n m_a m_b : ℕ}
    (hn : 0 < n) (hma : 0 < m_a) (hmb : 0 < m_b)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {c ct lam : ℝ} (hct : 0 ≤ ct) (hlam : 0 ≤ lam)
    (htick : tick.cost oracle weight ≤ ct)
    {extWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n)))}
    (hext : ∀ X Y, (extWit X Y).cost oracle weight ≤ c * (n : ℝ) ^ (2 + lam))
    (A B : Matrix (Fin n) (Fin n) ℤ)
    (Da : Fin n → Fin m_a → Finset (Fin n)) (Db : Fin n → Fin m_b → Finset (Fin n)) :
    (algo1 tick extWit A B Da Db).cost oracle weight ≤
      (c + 3 * ct) * (m_a : ℝ) * (m_b : ℝ) * (n : ℝ) ^ (2 + lam) := by
  have h := cost_algo1_le oracle weight tick htick hext A B Da Db
  have hma1 : (1 : ℝ) ≤ (m_a : ℝ) := by exact_mod_cast hma
  have hmb1 : (1 : ℝ) ≤ (m_b : ℝ) := by exact_mod_cast hmb
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum : (m_a : ℝ) + (m_b : ℝ) + (m_a : ℝ) * (m_b : ℝ) ≤ 3 * (m_a : ℝ) * (m_b : ℝ) := by
    nlinarith
  have hn2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 + lam) := by
    rw [← Real.rpow_natCast (n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith)
  have hmul : ((m_a : ℝ) + (m_b : ℝ) + (m_a : ℝ) * (m_b : ℝ)) * (n : ℝ) ^ 2 * ct ≤
      3 * ct * (m_a : ℝ) * (m_b : ℝ) * (n : ℝ) ^ (2 + lam) := by
    have h1 : ((m_a : ℝ) + (m_b : ℝ) + (m_a : ℝ) * (m_b : ℝ)) * (n : ℝ) ^ 2 ≤
        (3 * (m_a : ℝ) * (m_b : ℝ)) * (n : ℝ) ^ (2 + lam) :=
      mul_le_mul hsum hn2 (by positivity) (by positivity)
    nlinarith
  linarith

/-! ### Example 1 (`main.tex:569-602`) -/

/-- Row `a_4 = (1, 7, 3, 9, 8, 4)` from Example 1 (`main.tex:577`). -/
def example1Row : Fin 6 → ℤ := ![1, 7, 3, 9, 8, 4]

/-- Column `b_5 = (5, 11, 2, 7, 13, 10)` from Example 1 (`main.tex:578`). -/
def example1Col : Fin 6 → ℤ := ![5, 11, 2, 7, 13, 10]

/-- Three non-decreasing subsequences of `example1Row` (`main.tex:581-583`). -/
def example1RowDecomp : Fin 3 → Finset (Fin 6)
  | ⟨0, _⟩ => {0, 2, 5}
  | ⟨1, _⟩ => {1, 4}
  | ⟨2, _⟩ => {3}

/-- Two non-decreasing subsequences of `example1Col` (`main.tex:585`). -/
def example1ColDecomp : Fin 2 → Finset (Fin 6)
  | ⟨0, _⟩ => {0, 1, 4}
  | ⟨1, _⟩ => {2, 3, 5}

/-- Verification of Example 1 (`main.tex:569-602`): the decompositions are non-decreasing and
the `(min,+)` inner product of `example1Row` and `example1Col` equals `5`. -/
theorem example1_verified :
    IsNonDecrDecomp example1Row example1RowDecomp ∧
    IsNonDecrDecomp example1Col example1ColDecomp ∧
    intMinPlusMatMul (by decide : 0 < 6)
      (Matrix.of fun _ k => example1Row k) (Matrix.of fun k _ => example1Col k) 3 4 = 5 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro k; fin_cases k
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
  · intro o a ha b hb hab
    fin_cases o <;> simp only [example1RowDecomp, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at ha hb <;>
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact le_rfl | decide | (exfalso; revert hab; decide)
  · intro k; fin_cases k
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  · intro r a ha b hb hab
    fin_cases r <;> simp only [example1ColDecomp, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at ha hb <;>
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact le_rfl | decide | (exfalso; revert hab; decide)
  · refine le_antisymm ?_ ?_
    · exact (intMinPlusMatMul_le _ _ _ 3 4 2).trans (by decide)
    · rw [le_intMinPlusMatMul_iff]
      intro k; fin_cases k <;> decide

/-! ### Algorithm 2 & Theorem 2 -/

/-- **Algorithm 2** (`\label{fig: algo2}`, `main.tex:625-688`): computes the $(\min,+)$ matrix
product of `A` and `B` when each row of `A` is decomposed into `m` monotone subsequences `Da`
(each non-decreasing or non-increasing) and each column of `B` has at most `c` distinct values. -/
def algo2 {Q : Type → Type} {n m c : ℕ} (tick : FreeM Q Unit)
    (minWit maxWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n))))
    (A B : Matrix (Fin n) (Fin n) ℤ)
    (Da : Fin n → Fin m → Finset (Fin n)) (isNonDecr : Fin n → Fin m → Bool) :
    FreeM Q (Matrix (Fin n) (Fin n) (WithTop ℤ)) := do
  let Db ← tabulate n fun j => uniformDecompQ tick c (fun k => B k j)
  let A_bool ← tabulate m fun o =>
    tabulateMatrix n fun i k => do tick; pure (charVec (Da i o) k)
  let B_bool ← tabulate c fun r =>
    tabulateMatrix n fun k j => do tick; pure (charVec (Db j r) k)
  foldFinM m
    (fun o C₁ =>
      foldFinM c
        (fun r C₂ => do
          let Wmin ← minWit (A_bool o) (B_bool r)
          let Wmax ← maxWit (A_bool o) (B_bool r)
          updateMatPassQ tick
            (fun i j =>
              (if isNonDecr i o then Wmin i j else Wmax i j).map fun k => A i k + B k j)
            C₂)
        C₁)
    (Matrix.of fun _ _ => ⊤)

/-- **Theorem 2 (Condition 1 correctness)** (`\label{theo: mat1}`, `main.tex:707-769`):
if each column of `B` has at most `c` distinct values and each row of `A` is decomposed into `m`
monotone subsequences (with `isNonDecr i o` flagging non-decreasing vs non-increasing), then
`algo2` computes the exact $(\min,+)$ matrix product of `A` and `B`. -/
theorem eval_algo2_cond1 {Q : Type → Type} {n m c : ℕ} (hn : 0 < n)
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {minWit maxWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n)))}
    (hmin : ∀ X Y, IsMinMatWitnessMatrix X Y ((minWit X Y).eval oracle))
    (hmax : ∀ X Y, IsMaxMatWitnessMatrix X Y ((maxWit X Y).eval oracle))
    (A B : Matrix (Fin n) (Fin n) ℤ)
    {Da : Fin n → Fin m → Finset (Fin n)} {isNonDecr : Fin n → Fin m → Bool}
    (hDa_cov : ∀ i, IsCovering (Da i))
    (hDa_dir : ∀ i o, if isNonDecr i o then MonotoneOn (fun k => A i k) (Da i o)
      else AntitoneOn (fun k => A i k) (Da i o))
    (hB_vals : ∀ j, HasDistinctValueBound (fun k => B k j) c) :
    (algo2 (c := c) tick minWit maxWit A B Da isNonDecr).eval oracle =
      Matrix.of fun i j => WithTop.some (intMinPlusMatMul hn A B i j) := by
  let Db : Fin n → Fin c → Finset (Fin n) := fun j => uniformDecompPure c (fun k => B k j)
  have hDb : ∀ j, IsUniformDecomp (fun k => B k j) (Db j) :=
    fun j => uniformDecompPure_spec (hB_vals j)
  let Wmin : Fin m → Fin c → Matrix (Fin n) (Fin n) (Option (Fin n)) :=
    fun o r => (minWit (charMatrixRows Da o) (charMatrixCols Db r)).eval oracle
  let Wmax : Fin m → Fin c → Matrix (Fin n) (Fin n) (Option (Fin n)) :=
    fun o r => (maxWit (charMatrixRows Da o) (charMatrixCols Db r)).eval oracle
  let G : Fin m → Fin c → Fin n → Fin n → Option ℤ := fun o r i j =>
    (if isNonDecr i o then Wmin o r i j else Wmax o r i j).map fun k => A i k + B k j
  have heval : (algo2 (c := c) tick minWit maxWit A B Da isNonDecr).eval oracle =
      foldFin m (fun o C₁ =>
        foldFin c (fun r C₂ => Matrix.of (updateMatWithOption (G o r) C₂)) C₁)
        (Matrix.of fun _ _ => ⊤) := by
    simp only [algo2, FreeM.eval_bind, eval_tabulate, eval_tabulateMatrix, FreeM.eval_pure,
      eval_uniformDecompQ]
    exact eval_foldFinM oracle m _ _ (fun o C₁ =>
      eval_foldFinM oracle c _ _ (fun r C₂ => by
        simp [FreeM.eval_bind, eval_updateMatPassQ, matrix_of_charVec_rows,
          matrix_of_charVec_cols, G, Wmin, Wmax, Db]) C₁) _
  refine foldFin2_mat_eval_eq hn A B G heval (fun i j k _ => ?_) (fun i j o r x hx => ?_)
  · obtain ⟨o, hko⟩ := hDa_cov i k
    obtain ⟨r, hkr⟩ := (hDb j).1 k
    have hwit : IsMatWitness (charMatrixRows Da o) (charMatrixCols Db r) i j k :=
      (isMatWitness_charMatrix_iff Da Db o r i j k).mpr ⟨hko, hkr⟩
    by_cases hdir : isNonDecr i o = true
    · have hmono : MonotoneOn (fun k => A i k) (Da i o) := by simpa [hdir] using hDa_dir i o
      obtain ⟨k₀, hk₀_eq, hk₀_min⟩ := (hmin _ _).some_of_witness hwit
      have hk₀_m : IsMinMatWitness (Matrix.of fun _ c' => charVec (Da i o) c')
          (Matrix.of fun r' _ => charVec (Db j r) r') i j k₀ :=
        ⟨(isMatWitness_charMatrix_single_iff Da Db o r i j k₀).mpr hk₀_min.1,
          fun k' hk' => hk₀_min.2 k'
            ((isMatWitness_charMatrix_single_iff Da Db o r i j k').mp hk')⟩
      refine ⟨o, r, A i k₀ + B k₀ j, by simp [G, Wmin, hdir, hk₀_eq],
        remark2_nondecr A B i j hmono ((hDb j).2 r) hk₀_m k hko hkr⟩
    · have hanti : AntitoneOn (fun k => A i k) (Da i o) := by simpa [hdir] using hDa_dir i o
      obtain ⟨k₀, hk₀_eq, hk₀_max⟩ := (hmax _ _).some_of_witness hwit
      have hk₀_m : IsMaxMatWitness (Matrix.of fun _ c' => charVec (Da i o) c')
          (Matrix.of fun r' _ => charVec (Db j r) r') i j k₀ :=
        ⟨(isMatWitness_charMatrix_single_iff Da Db o r i j k₀).mpr hk₀_max.1,
          fun k' hk' => hk₀_max.2 k'
            ((isMatWitness_charMatrix_single_iff Da Db o r i j k').mp hk')⟩
      refine ⟨o, r, A i k₀ + B k₀ j, by simp [G, Wmax, hdir, hk₀_eq],
        remark2_nonincr A B i j hanti ((hDb j).2 r) hk₀_m k hko hkr⟩
  · simp only [G, Option.map_eq_some_iff] at hx
    obtain ⟨k, _, rfl⟩ := hx
    exact intMinPlusMatMul_le hn A B i j k

/-- **Algorithm 2 (Condition 2, via transpose)** (`\label{theo: mat1}`, `main.tex:715-727`):
reduces Condition 2 (rows of `A` have `≤ c` distinct values, columns of `B` decomposed into `m`
monotone subsequences) to Condition 1 via `(A ⋆ B)ᵀ = Bᵀ ⋆ Aᵀ`. -/
def algo2Cond2 {Q : Type → Type} {n m c : ℕ} (tick : FreeM Q Unit)
    (minWit maxWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n))))
    (A B : Matrix (Fin n) (Fin n) ℤ)
    (Db : Fin n → Fin m → Finset (Fin n)) (isNonDecr : Fin n → Fin m → Bool) :
    FreeM Q (Matrix (Fin n) (Fin n) (WithTop ℤ)) :=
  Matrix.transpose <$> algo2 (c := c) tick minWit maxWit Bᵀ Aᵀ Db isNonDecr

/-- **Theorem 2 (Condition 2 correctness)** (`\label{theo: mat1}`, `main.tex:715-727`). -/
theorem eval_algo2_cond2 {Q : Type → Type} {n m c : ℕ} (hn : 0 < n)
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {minWit maxWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n)))}
    (hmin : ∀ X Y, IsMinMatWitnessMatrix X Y ((minWit X Y).eval oracle))
    (hmax : ∀ X Y, IsMaxMatWitnessMatrix X Y ((maxWit X Y).eval oracle))
    (A B : Matrix (Fin n) (Fin n) ℤ)
    {Db : Fin n → Fin m → Finset (Fin n)} {isNonDecr : Fin n → Fin m → Bool}
    (hDb_cov : ∀ j, IsCovering (Db j))
    (hDb_dir : ∀ j o, if isNonDecr j o then MonotoneOn (fun k => B k j) (Db j o)
      else AntitoneOn (fun k => B k j) (Db j o))
    (hA_vals : ∀ i, HasDistinctValueBound (fun k => A i k) c) :
    (algo2Cond2 (c := c) tick minWit maxWit A B Db isNonDecr).eval oracle =
      Matrix.of fun i j => WithTop.some (intMinPlusMatMul hn A B i j) := by
  simp only [algo2Cond2, FreeM.eval_map]
  rw [eval_algo2_cond1 (c := c) hn oracle tick hmin hmax Bᵀ Aᵀ hDb_cov hDb_dir hA_vals]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  have ht := congrFun (congrFun (intMinPlusMatMul_transpose hn A B) j) i
  simp only [Matrix.transpose_apply] at ht
  rw [ht]

/-- **Theorem 2 (exact cost bound)**: `algo2` (and `algo2Cond2`) makes
`2 * m * c` witness-BMM calls and at most `(m + c + m * c + 2 * c) * n²` ticks. -/
theorem cost_algo2_le {Q : Type → Type} {n m c : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct τ : ℝ} (htick : tick.cost oracle weight ≤ ct)
    {minWit maxWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n)))}
    (hmin : ∀ X Y, (minWit X Y).cost oracle weight ≤ τ)
    (hmax : ∀ X Y, (maxWit X Y).cost oracle weight ≤ τ)
    (A B : Matrix (Fin n) (Fin n) ℤ)
    (Da : Fin n → Fin m → Finset (Fin n)) (isNonDecr : Fin n → Fin m → Bool) :
    (algo2 (c := c) tick minWit maxWit A B Da isNonDecr).cost oracle weight ≤
      2 * (m : ℝ) * (c : ℝ) * τ +
        ((m : ℝ) + 3 * (c : ℝ) + (m : ℝ) * (c : ℝ)) * (n : ℝ) ^ 2 * ct := by
  rw [algo2, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind]
  simp only [cost_tabulate, cost_tabulateMatrix]
  have hU : ∑ j : Fin n, (uniformDecompQ tick c (fun k => B k j)).cost oracle weight ≤
      2 * (c : ℝ) * (n : ℝ) ^ 2 * ct := by
    calc _ ≤ ∑ _j : Fin n, (2 * (c : ℝ) * (n : ℝ) * ct) :=
          Finset.sum_le_sum fun j _ => cost_uniformDecompQ_le oracle weight tick htick c _
      _ = 2 * (c : ℝ) * (n : ℝ) ^ 2 * ct := by simp [sq]; ring
  have hA : ∑ _o : Fin m, ∑ _i : Fin n, ∑ _k : Fin n,
      (do tick; pure (charVec (Da _i _o) _k)).cost oracle weight ≤ (m : ℝ) * (n : ℝ) ^ 2 * ct := by
    calc _ ≤ ∑ _o : Fin m, ∑ _i : Fin n, ∑ _k : Fin n, ct :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => by simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
      _ = (m : ℝ) * (n : ℝ) ^ 2 * ct := by simp [sq]; ring
  let Db_v := (tabulate n fun j => uniformDecompQ tick c (fun k => B k j)).eval oracle
  have hB : ∑ _r : Fin c, ∑ _k : Fin n, ∑ _j : Fin n,
      (do tick; pure (charVec (Db_v _j _r) _k)).cost oracle weight ≤
        (c : ℝ) * (n : ℝ) ^ 2 * ct := by
    calc _ ≤ ∑ _r : Fin c, ∑ _k : Fin n, ∑ _j : Fin n, ct :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => by simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
      _ = (c : ℝ) * (n : ℝ) ^ 2 * ct := by simp [sq]; ring
  let Ab := (tabulate m fun o =>
    tabulateMatrix n fun i k => do tick; pure (charVec (Da i o) k)).eval oracle
  let Bb := (tabulate c fun r =>
    tabulateMatrix n fun k j => do tick; pure (charVec (Db_v j r) k)).eval oracle
  let finner (o : Fin m) : Fin c → Matrix (Fin n) (Fin n) (WithTop ℤ) →
      FreeM Q (Matrix (Fin n) (Fin n) (WithTop ℤ)) :=
    fun r C₂ => do
      let Wmin ← minWit (Ab o) (Bb r)
      let Wmax ← maxWit (Ab o) (Bb r)
      updateMatPassQ tick
        (fun i j => (if isNonDecr i o then Wmin i j else Wmax i j).map fun k => A i k + B k j)
        C₂
  let fouter : Fin m → Matrix (Fin n) (Fin n) (WithTop ℤ) →
      FreeM Q (Matrix (Fin n) (Fin n) (WithTop ℤ)) :=
    fun o C₁ => foldFinM c (finner o) C₁
  have hfold : (foldFinM m fouter (Matrix.of fun _ _ => ⊤)).cost oracle weight ≤
      (m : ℝ) * ((c : ℝ) * (2 * τ + (n : ℝ) ^ 2 * ct)) := by
    have h := cost_foldFinM_le oracle weight m fouter ((c : ℝ) * (2 * τ + (n : ℝ) ^ 2 * ct))
      (fun o C₁ => by
        have hinner := cost_foldFinM_le oracle weight c (finner o) (2 * τ + (n : ℝ) ^ 2 * ct)
          (fun r C₂ => by
            dsimp only [finner]
            rw [FreeM.cost_bind, FreeM.cost_bind]
            have h1 := hmin (Ab o) (Bb r)
            have h2 := hmax (Ab o) (Bb r)
            exact (add_le_add h1
              (add_le_add h2 (cost_updateMatPassQ_le oracle weight tick htick _ C₂))).trans_eq
              (by ring)) C₁
        simpa only [nsmul_eq_mul] using hinner) (Matrix.of fun _ _ => ⊤)
    simpa only [nsmul_eq_mul] using h
  linarith

/-- **Theorem 2 (asymptotic $O(mc n^{2+\lambda})$ bound, in particular $O(mc n^{2.569})$)**
(`\label{theo: mat1}`, `main.tex:707-723`). -/
theorem cost_algo2_le_rpow {Q : Type → Type} {n m c : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hc : 0 < c)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {c_wit ct lam : ℝ} (hct : 0 ≤ ct) (hlam : 0 ≤ lam)
    (htick : tick.cost oracle weight ≤ ct)
    {minWit maxWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n)))}
    (hmin : ∀ X Y, (minWit X Y).cost oracle weight ≤ c_wit * (n : ℝ) ^ (2 + lam))
    (hmax : ∀ X Y, (maxWit X Y).cost oracle weight ≤ c_wit * (n : ℝ) ^ (2 + lam))
    (A B : Matrix (Fin n) (Fin n) ℤ)
    (Da : Fin n → Fin m → Finset (Fin n)) (isNonDecr : Fin n → Fin m → Bool) :
    (algo2 (c := c) tick minWit maxWit A B Da isNonDecr).cost oracle weight ≤
      (2 * c_wit + 5 * ct) * (m : ℝ) * (c : ℝ) * (n : ℝ) ^ (2 + lam) := by
  have h := cost_algo2_le (c := c) oracle weight tick htick hmin hmax A B Da isNonDecr
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum : (m : ℝ) + 3 * (c : ℝ) + (m : ℝ) * (c : ℝ) ≤ 5 * (m : ℝ) * (c : ℝ) := by nlinarith
  have hn2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 + lam) := by
    rw [← Real.rpow_natCast (n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith)
  have hmul : ((m : ℝ) + 3 * (c : ℝ) + (m : ℝ) * (c : ℝ)) * (n : ℝ) ^ 2 * ct ≤
      5 * ct * (m : ℝ) * (c : ℝ) * (n : ℝ) ^ (2 + lam) := by
    have h1 := mul_le_mul hsum hn2 (by positivity) (by positivity)
    nlinarith
  linarith

/-! ### Corollary 1 (`\label{cor: mm}`, `main.tex:778-792`) -/

/-- **Corollary 1 algorithm (column-bounded `B`)**: first runs our proved Fact 4
(`greedyMonotoneDecompQ`) on every row of `A` to decompose each row into at most
`m₁ * (⌊log₂ n⌋ + 1)` monotone subsequences in $O(n^{2.5} \log n)$ time, then calls `algo2`. -/
noncomputable def algoCor1ColBounded {Q : Type → Type} {n m₁ c_b : ℕ} (tick : FreeM Q Unit)
    (minWit maxWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n))))
    (A B : Matrix (Fin n) (Fin n) ℤ) : FreeM Q (Matrix (Fin n) (Fin n) (WithTop ℤ)) := do
  let m' := m₁ * (Nat.log 2 n + 1)
  let raw ← tabulate n fun i => greedyMonotoneDecompQ tick (fun k => A i k) Finset.univ
  let Da : Fin n → Fin m' → Finset (Fin n) := fun i o => (raw i).getD o.1 ∅
  let isNonDecr : Fin n → Fin m' → Bool := fun i o =>
    decide (MonotoneOn (fun k => A i k) (Da i o))
  algo2 (c := c_b) tick minWit maxWit A B Da isNonDecr

/-- **Corollary 1 algorithm (row-bounded `A`)**: runs `greedyMonotoneDecompQ` on every column of
`B`, then calls `algo2Cond2`. -/
noncomputable def algoCor1RowBounded {Q : Type → Type} {n m₂ c_a : ℕ} (tick : FreeM Q Unit)
    (minWit maxWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n))))
    (A B : Matrix (Fin n) (Fin n) ℤ) : FreeM Q (Matrix (Fin n) (Fin n) (WithTop ℤ)) :=
  Matrix.transpose <$> algoCor1ColBounded (m₁ := m₂) (c_b := c_a) tick minWit maxWit Bᵀ Aᵀ

/-- **Corollary 1 (column-bounded correctness)** (`\label{cor: mm}`, `main.tex:778-792`). -/
theorem eval_algoCor1ColBounded {Q : Type → Type} {n m₁ c_b : ℕ} (hn : 0 < n)
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {minWit maxWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n)))}
    (hmin : ∀ X Y, IsMinMatWitnessMatrix X Y ((minWit X Y).eval oracle))
    (hmax : ∀ X Y, IsMaxMatWitnessMatrix X Y ((maxWit X Y).eval oracle))
    (A B : Matrix (Fin n) (Fin n) ℤ)
    (hm₁ : ∀ i : Fin n, monCount (fun k => A i k) ≤ m₁)
    (hB : ∀ j : Fin n, HasDistinctValueBound (fun k => B k j) c_b) :
    (algoCor1ColBounded (m₁ := m₁) (c_b := c_b) tick minWit maxWit A B).eval oracle =
      Matrix.of fun i j => WithTop.some (intMinPlusMatMul hn A B i j) := by
  simp only [algoCor1ColBounded, FreeM.eval_bind, eval_tabulate, eval_greedyMonotoneDecompQ]
  set m' := m₁ * (Nat.log 2 n + 1)
  let raw : Fin n → List (Finset (Fin n)) := fun i =>
    PaperLib.Order.greedyMonotoneDecomp (fun k => A i k) (patienceMaxStep (fun k => A i k))
      (isMaxMonotoneStep_patienceMaxStep _) Finset.univ
  refine eval_algo2_cond1 hn oracle tick hmin hmax A B (c := c_b) ?_ ?_ hB
  · intro i k
    have hcov := (PaperLib.Order.greedyMonotoneDecomp_cover (fun q => A i q)
      (patienceMaxStep _) (isMaxMonotoneStep_patienceMaxStep _) Finset.univ).1 k
      (Finset.mem_univ k)
    obtain ⟨S, hSm, hkS⟩ := hcov
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hSm
    have hlen : (raw i).length ≤ m' :=
      (PaperLib.Order.greedyMonotoneDecomp_length_le hn _ _ _).trans
        (Nat.mul_le_mul_right _ (hm₁ i))
    refine ⟨⟨idx, lt_of_lt_of_le hidx hlen⟩, ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using hkS
  · intro i o
    change if decide (MonotoneOn (fun k => A i k) ((raw i).getD o.1 ∅)) = true then
        MonotoneOn (fun k => A i k) ((raw i).getD o.1 ∅)
      else AntitoneOn (fun k => A i k) ((raw i).getD o.1 ∅)
    by_cases hmono : MonotoneOn (fun k => A i k) ((raw i).getD o.1 ∅)
    · rw [ite_eq_left (decide_eq_true hmono)]
      exact hmono
    · rw [ite_eq_right (by simpa using hmono)]
      by_cases hlt : o.1 < (raw i).length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hmono ⊢
        have hmem := (PaperLib.Order.greedyMonotoneDecomp_cover (fun q => A i q)
          (patienceMaxStep _) (isMaxMonotoneStep_patienceMaxStep _) Finset.univ).2
          (raw i)[o.1] (List.getElem_mem hlt)
        exact ((PaperLib.Order.isMonotoneSubseq_iff _ _).mp hmem.2).resolve_left hmono
      · have hemp : (raw i).getD o.1 ∅ = ∅ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hlt)]; rfl
        rw [hemp]; simp [AntitoneOn]

/-- **Corollary 1 (row-bounded correctness)** (`\label{cor: mm}`, `main.tex:778-792`). -/
theorem eval_algoCor1RowBounded {Q : Type → Type} {n m₂ c_a : ℕ} (hn : 0 < n)
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {minWit maxWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n)))}
    (hmin : ∀ X Y, IsMinMatWitnessMatrix X Y ((minWit X Y).eval oracle))
    (hmax : ∀ X Y, IsMaxMatWitnessMatrix X Y ((maxWit X Y).eval oracle))
    (A B : Matrix (Fin n) (Fin n) ℤ)
    (hm₂ : ∀ j : Fin n, monCount (fun k => B k j) ≤ m₂)
    (hA : ∀ i : Fin n, HasDistinctValueBound (fun k => A i k) c_a) :
    (algoCor1RowBounded (m₂ := m₂) (c_a := c_a) tick minWit maxWit A B).eval oracle =
      Matrix.of fun i j => WithTop.some (intMinPlusMatMul hn A B i j) := by
  simp only [algoCor1RowBounded, FreeM.eval_map]
  rw [eval_algoCor1ColBounded hn oracle tick hmin hmax Bᵀ Aᵀ hm₂ hA]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  have ht := congrFun (congrFun (intMinPlusMatMul_transpose hn A B) j) i
  simp only [Matrix.transpose_apply] at ht
  rw [ht]

private theorem cost_cast_nat_real {Q : Type → Type} {α : Type}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℕ) (p : FreeM Q α) :
    ((p.cost oracle weight : ℕ) : ℝ) = p.cost oracle (fun q => (weight q : ℝ)) := by
  induction p with
  | pure _ =>
    change ((0 : ℕ) : ℝ) = 0
    exact Nat.cast_zero
  | lift_bind op cont ih =>
    change ((weight op + (cont (oracle op)).cost oracle weight : ℕ) : ℝ) =
      (weight op : ℝ) + (cont (oracle op)).cost oracle (fun q => (weight q : ℝ))
    rw [Nat.cast_add, ih]

/-- **Corollary 1 (asymptotic $O(m_1 c_b n^{2+\lambda} \log n)$ bound, specifically
$O(m_1 c_b n^{2.569} \log n)$ for `λ = 0.569 ≥ 1/2`)** (`\label{cor: mm}`, `main.tex:778-792`). -/
theorem cost_algoCor1ColBounded_le_rpow {Q : Type → Type} {n m₁ c_b : ℕ}
    (hn : 0 < n) (hm₁ : 0 < m₁) (hc_b : 0 < c_b)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℕ)
    (tick : FreeM Q Unit) {c_wit : ℝ} {ct : ℕ} {lam : ℝ}
    (hlam : (1 / 2 : ℝ) ≤ lam)
    (htick : tick.cost oracle weight ≤ ct)
    {minWit maxWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n)))}
    (hmin : ∀ X Y, (((minWit X Y).cost oracle weight : ℕ) : ℝ) ≤ c_wit * (n : ℝ) ^ (2 + lam))
    (hmax : ∀ X Y, (((maxWit X Y).cost oracle weight : ℕ) : ℝ) ≤ c_wit * (n : ℝ) ^ (2 + lam))
    (A B : Matrix (Fin n) (Fin n) ℤ) :
    (((algoCor1ColBounded (m₁ := m₁) (c_b := c_b) tick minWit maxWit A B).cost oracle weight : ℕ) :
        ℝ) ≤
      (2 * c_wit + 7 * (ct : ℝ)) * (m₁ : ℝ) * (c_b : ℝ) *
        (n : ℝ) ^ (2 + lam) * (Nat.log 2 n + 1 : ℝ) := by
  rw [cost_cast_nat_real, algoCor1ColBounded, FreeM.cost_bind, cost_tabulate]
  have htick_r : tick.cost oracle (fun q => (weight q : ℝ)) ≤ (ct : ℝ) := by
    rw [← cost_cast_nat_real]; exact_mod_cast htick
  have hpart1 : ∑ i : Fin n,
      (greedyMonotoneDecompQ tick (fun k => A i k) Finset.univ).cost oracle
        (fun q => (weight q : ℝ)) ≤
      2 * (ct : ℝ) * (n : ℝ) ^ (5 / 2 : ℝ) * (Nat.log 2 n + 1 : ℝ) := by
    have hstep : ∀ i : Fin n,
        (greedyMonotoneDecompQ tick (fun k => A i k) Finset.univ).cost oracle
          (fun q => (weight q : ℝ)) ≤
        2 * (ct : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 1 : ℝ) := fun i => by
      rw [← cost_cast_nat_real]
      simpa only [Finset.card_univ, Fintype.card_fin] using
        cost_greedyMonotoneDecompQ_le oracle weight tick htick (fun k => A i k) Finset.univ
    have hpow : (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]; norm_num
    calc _ ≤ ∑ _i : Fin n, (2 * (ct : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 1 : ℝ)) :=
          Finset.sum_le_sum fun i _ => hstep i
      _ = (n : ℝ) * (2 * (ct : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 1 : ℝ)) := by simp
      _ = 2 * (ct : ℝ) * ((n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) * (Nat.log 2 n + 1 : ℝ) := by ring
      _ = 2 * (ct : ℝ) * (n : ℝ) ^ (5 / 2 : ℝ) * (Nat.log 2 n + 1 : ℝ) := by rw [hpow]
  have hm'_pos : 0 < m₁ * (Nat.log 2 n + 1) := Nat.mul_pos hm₁ (Nat.succ_pos _)
  let raw_v := (tabulate n fun i => greedyMonotoneDecompQ tick (fun k => A i k) Finset.univ).eval
    oracle
  let Da_v : Fin n → Fin (m₁ * (Nat.log 2 n + 1)) → Finset (Fin n) :=
    fun i o => (raw_v i).getD o.1 ∅
  let isND_v : Fin n → Fin (m₁ * (Nat.log 2 n + 1)) → Bool := fun i o =>
    decide (MonotoneOn (fun k => A i k) (Da_v i o))
  have hpart2 : (algo2 (c := c_b) tick minWit maxWit A B Da_v isND_v).cost oracle
      (fun q => (weight q : ℝ)) ≤
      (2 * c_wit + 5 * (ct : ℝ)) * ((m₁ * (Nat.log 2 n + 1) : ℕ) : ℝ) * (c_b : ℝ) *
        (n : ℝ) ^ (2 + lam) :=
    cost_algo2_le_rpow hn hm'_pos hc_b oracle (fun q => (weight q : ℝ)) tick
      (Nat.cast_nonneg ct) (by linarith) htick_r
      (fun X Y => by rw [← cost_cast_nat_real]; exact hmin X Y)
      (fun X Y => by rw [← cost_cast_nat_real]; exact hmax X Y) A B Da_v isND_v
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm1_r : (1 : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm₁
  have hcb_r : (1 : ℝ) ≤ (c_b : ℝ) := by exact_mod_cast hc_b
  have hpow_le : (n : ℝ) ^ (5 / 2 : ℝ) ≤ (n : ℝ) ^ (2 + lam) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have h1 : 2 * (ct : ℝ) * (n : ℝ) ^ (5 / 2 : ℝ) * (Nat.log 2 n + 1 : ℝ) ≤
      2 * (ct : ℝ) * (m₁ : ℝ) * (c_b : ℝ) * (n : ℝ) ^ (2 + lam) * (Nat.log 2 n + 1 : ℝ) := by
    have hmc : (1 : ℝ) ≤ (m₁ : ℝ) * (c_b : ℝ) := by nlinarith
    have hnn : (n : ℝ) ^ (5 / 2 : ℝ) ≤ (m₁ : ℝ) * (c_b : ℝ) * (n : ℝ) ^ (2 + lam) := by
      calc (n : ℝ) ^ (5 / 2 : ℝ) ≤ (n : ℝ) ^ (2 + lam) := hpow_le
        _ = 1 * (n : ℝ) ^ (2 + lam) := (one_mul _).symm
        _ ≤ (m₁ : ℝ) * (c_b : ℝ) * (n : ℝ) ^ (2 + lam) :=
            mul_le_mul_of_nonneg_right hmc (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hnn (by positivity : (0 : ℝ) ≤ 2 * (ct : ℝ))
    have hmul2 := mul_le_mul_of_nonneg_right hmul
      (by positivity : (0 : ℝ) ≤ (Nat.log 2 n + 1 : ℝ))
    linarith
  have h2 : (2 * c_wit + 5 * (ct : ℝ)) * ((m₁ * (Nat.log 2 n + 1) : ℕ) : ℝ) * (c_b : ℝ) *
      (n : ℝ) ^ (2 + lam) =
      (2 * c_wit + 5 * (ct : ℝ)) * (m₁ : ℝ) * (c_b : ℝ) * (n : ℝ) ^ (2 + lam) *
        (Nat.log 2 n + 1 : ℝ) := by
    push_cast; ring
  linarith

/-- **Corollary 1 (row-bounded $O(m_2 c_a n^{2+\lambda} \log n)$ bound)**. -/
theorem cost_algoCor1RowBounded_le_rpow {Q : Type → Type} {n m₂ c_a : ℕ}
    (hn : 0 < n) (hm₂ : 0 < m₂) (hc_a : 0 < c_a)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℕ)
    (tick : FreeM Q Unit) {c_wit : ℝ} {ct : ℕ} {lam : ℝ}
    (hlam : (1 / 2 : ℝ) ≤ lam) (htick : tick.cost oracle weight ≤ ct)
    {minWit maxWit : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) (Option (Fin n)))}
    (hmin : ∀ X Y, (((minWit X Y).cost oracle weight : ℕ) : ℝ) ≤ c_wit * (n : ℝ) ^ (2 + lam))
    (hmax : ∀ X Y, (((maxWit X Y).cost oracle weight : ℕ) : ℝ) ≤ c_wit * (n : ℝ) ^ (2 + lam))
    (A B : Matrix (Fin n) (Fin n) ℤ) :
    (((algoCor1RowBounded (m₂ := m₂) (c_a := c_a) tick minWit maxWit A B).cost oracle weight : ℕ) :
        ℝ) ≤
      (2 * c_wit + 7 * (ct : ℝ)) * (m₂ : ℝ) * (c_a : ℝ) *
        (n : ℝ) ^ (2 + lam) * (Nat.log 2 n + 1 : ℝ) := by
  simpa only [algoCor1RowBounded, FreeM.cost_map] using
    cost_algoCor1ColBounded_le_rpow hn hm₂ hc_a oracle weight tick hlam htick hmin hmax Bᵀ Aᵀ

/-! ### Remark 3 (`main.tex:800-809`): $O(c_a c_b n^\omega)$ via Boolean Matrix Products -/

/-- **Remark 3 algorithm** (`main.tex:800-809`): when each row of `A` ranges over `≤ c_a` values
and each column of `B` ranges over `≤ c_b` values, computes the $(\min,+)$ matrix product by
`c_a * c_b` Boolean matrix products. -/
def algoRemark3 {Q : Type → Type} {n c_a c_b : ℕ} (tick : FreeM Q Unit)
    (bmm : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool))
    (A B : Matrix (Fin n) (Fin n) ℤ) : FreeM Q (Matrix (Fin n) (Fin n) (WithTop ℤ)) := do
  let Da ← tabulate n fun i => uniformDecompQ tick c_a (fun k => A i k)
  let Db ← tabulate n fun j => uniformDecompQ tick c_b (fun k => B k j)
  let A_bool ← tabulate c_a fun o =>
    tabulateMatrix n fun i k => do tick; pure (charVec (Da i o) k)
  let B_bool ← tabulate c_b fun r =>
    tabulateMatrix n fun k j => do tick; pure (charVec (Db j r) k)
  foldFinM c_a
    (fun o C₁ =>
      foldFinM c_b
        (fun r C₂ => do
          let D ← bmm (A_bool o) (B_bool r)
          updateMatPassQ tick
            (fun i j =>
              if D i j then
                if h1 : (Da i o).Nonempty then
                  if h2 : (Db j r).Nonempty then
                    some (A i ((Da i o).min' h1) + B ((Db j r).min' h2) j)
                  else none
                else none
              else none)
            C₂)
        C₁)
    (Matrix.of fun _ _ => ⊤)

/-- **Remark 3 correctness** (`main.tex:800-809`). -/
theorem eval_algoRemark3 {Q : Type → Type} {n c_a c_b : ℕ} (hn : 0 < n)
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {bmm : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool)}
    (hbmm : ∀ X Y, (bmm X Y).eval oracle = boolMatMul X Y)
    (A B : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i, HasDistinctValueBound (fun k => A i k) c_a)
    (hB : ∀ j, HasDistinctValueBound (fun k => B k j) c_b) :
    (algoRemark3 (c_a := c_a) (c_b := c_b) tick bmm A B).eval oracle =
      Matrix.of fun i j => WithTop.some (intMinPlusMatMul hn A B i j) := by
  let Da : Fin n → Fin c_a → Finset (Fin n) := fun i => uniformDecompPure c_a (fun k => A i k)
  let Db : Fin n → Fin c_b → Finset (Fin n) := fun j => uniformDecompPure c_b (fun k => B k j)
  have hDa : ∀ i, IsUniformDecomp (fun k => A i k) (Da i) :=
    fun i => uniformDecompPure_spec (hA i)
  have hDb : ∀ j, IsUniformDecomp (fun k => B k j) (Db j) :=
    fun j => uniformDecompPure_spec (hB j)
  let G : Fin c_a → Fin c_b → Fin n → Fin n → Option ℤ := fun o r i j =>
    if boolMatMul (charMatrixRows Da o) (charMatrixCols Db r) i j then
      if h1 : (Da i o).Nonempty then
        if h2 : (Db j r).Nonempty then
          some (A i ((Da i o).min' h1) + B ((Db j r).min' h2) j)
        else none
      else none
    else none
  have heval : (algoRemark3 (c_a := c_a) (c_b := c_b) tick bmm A B).eval oracle =
      foldFin c_a (fun o C₁ =>
        foldFin c_b (fun r C₂ => Matrix.of (updateMatWithOption (G o r) C₂)) C₁)
        (Matrix.of fun _ _ => ⊤) := by
    simp only [algoRemark3, FreeM.eval_bind, eval_tabulate, eval_tabulateMatrix, FreeM.eval_pure,
      eval_uniformDecompQ]
    exact eval_foldFinM oracle c_a _ _ (fun o C₁ =>
      eval_foldFinM oracle c_b _ _ (fun r C₂ => by
        simp [FreeM.eval_bind, eval_updateMatPassQ, hbmm, matrix_of_charVec_rows,
          matrix_of_charVec_cols, G, Da, Db]) C₁) _
  refine foldFin2_mat_eval_eq hn A B G heval (fun i j k _ => ?_) (fun i j o r x hx => ?_)
  · obtain ⟨o, hko⟩ := (hDa i).1 k
    obtain ⟨r, hkr⟩ := (hDb j).1 k
    have hD : boolMatMul (charMatrixRows Da o) (charMatrixCols Db r) i j = true := by
      rw [boolMatMul_eq_true_iff]
      exact ⟨k, by simp [hko], by simp [hkr]⟩
    have h1 : (Da i o).Nonempty := ⟨k, hko⟩
    have h2 : (Db j r).Nonempty := ⟨k, hkr⟩
    have hval_eq : A i ((Da i o).min' h1) + B ((Db j r).min' h2) j = A i k + B k j := by
      have hA_eq : A i ((Da i o).min' h1) = A i k := (hDa i).2 o (Finset.min'_mem _ h1) hko
      have hB_eq : B ((Db j r).min' h2) j = B k j := (hDb j).2 r (Finset.min'_mem _ h2) hkr
      rw [hA_eq, hB_eq]
    refine ⟨o, r, A i ((Da i o).min' h1) + B ((Db j r).min' h2) j, ?_, le_of_eq hval_eq⟩
    simp [G, hD, h1, h2]
  · dsimp only [G] at hx
    by_cases hD : boolMatMul (charMatrixRows Da o) (charMatrixCols Db r) i j = true
    · simp only [hD, ↓reduceIte] at hx
      by_cases h1 : (Da i o).Nonempty
      · simp only [h1, ↓reduceDIte] at hx
        by_cases h2 : (Db j r).Nonempty
        · simp only [h2, ↓reduceDIte, Option.some.injEq] at hx
          subst hx
          rw [boolMatMul_eq_true_iff] at hD
          obtain ⟨k, hkA, hkB⟩ := hD
          simp only [charMatrixRows_apply, charMatrixCols_apply, charVec_eq_true_iff] at hkA hkB
          have hA_eq : A i ((Da i o).min' h1) = A i k := (hDa i).2 o (Finset.min'_mem _ h1) hkA
          have hB_eq : B ((Db j r).min' h2) j = B k j := (hDb j).2 r (Finset.min'_mem _ h2) hkB
          rw [hA_eq, hB_eq]
          exact intMinPlusMatMul_le hn A B i j k
        · simp [h2] at hx
      · simp [h1] at hx
    · simp [hD] at hx

/-- **Remark 3 cost bound** (`main.tex:800-809`): `c_a * c_b` Boolean matrix products plus
`O(c_a * c_b * n²)` ticks, hence $O(c_a c_b n^\omega)$ whenever `bmm` runs in $O(n^\omega)$
($\omega \ge 2$). -/
theorem cost_algoRemark3_le_rpow {Q : Type → Type} {n c_a c_b : ℕ}
    (hn : 0 < n) (hca : 0 < c_a) (hcb : 0 < c_b)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {c_bmm ct omega : ℝ} (hct : 0 ≤ ct) (homega : 2 ≤ omega)
    (htick : tick.cost oracle weight ≤ ct)
    {bmm : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool)}
    (hbmm : ∀ X Y, (bmm X Y).cost oracle weight ≤ c_bmm * (n : ℝ) ^ omega)
    (A B : Matrix (Fin n) (Fin n) ℤ) :
    (algoRemark3 (c_a := c_a) (c_b := c_b) tick bmm A B).cost oracle weight ≤
      (c_bmm + 7 * ct) * (c_a : ℝ) * (c_b : ℝ) * (n : ℝ) ^ omega := by
  rw [algoRemark3, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind]
  simp only [cost_tabulate, cost_tabulateMatrix]
  have hUa : ∑ i : Fin n, (uniformDecompQ tick c_a (fun k => A i k)).cost oracle weight ≤
      2 * (c_a : ℝ) * (n : ℝ) ^ 2 * ct := by
    calc _ ≤ ∑ _i : Fin n, (2 * (c_a : ℝ) * (n : ℝ) * ct) :=
          Finset.sum_le_sum fun i _ => cost_uniformDecompQ_le oracle weight tick htick c_a _
      _ = 2 * (c_a : ℝ) * (n : ℝ) ^ 2 * ct := by simp [sq]; ring
  have hUb : ∑ j : Fin n, (uniformDecompQ tick c_b (fun k => B k j)).cost oracle weight ≤
      2 * (c_b : ℝ) * (n : ℝ) ^ 2 * ct := by
    calc _ ≤ ∑ _j : Fin n, (2 * (c_b : ℝ) * (n : ℝ) * ct) :=
          Finset.sum_le_sum fun j _ => cost_uniformDecompQ_le oracle weight tick htick c_b _
      _ = 2 * (c_b : ℝ) * (n : ℝ) ^ 2 * ct := by simp [sq]; ring
  let Da_v := (tabulate n fun i => uniformDecompQ tick c_a (fun k => A i k)).eval oracle
  let Db_v := (tabulate n fun j => uniformDecompQ tick c_b (fun k => B k j)).eval oracle
  have hA : ∑ _o : Fin c_a, ∑ _i : Fin n, ∑ _k : Fin n,
      (do tick; pure (charVec (Da_v _i _o) _k)).cost oracle weight ≤
        (c_a : ℝ) * (n : ℝ) ^ 2 * ct := by
    calc _ ≤ ∑ _o : Fin c_a, ∑ _i : Fin n, ∑ _k : Fin n, ct :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => by simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
      _ = (c_a : ℝ) * (n : ℝ) ^ 2 * ct := by simp [sq]; ring
  have hB : ∑ _r : Fin c_b, ∑ _k : Fin n, ∑ _j : Fin n,
      (do tick; pure (charVec (Db_v _j _r) _k)).cost oracle weight ≤
        (c_b : ℝ) * (n : ℝ) ^ 2 * ct := by
    calc _ ≤ ∑ _r : Fin c_b, ∑ _k : Fin n, ∑ _j : Fin n, ct :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => by simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
      _ = (c_b : ℝ) * (n : ℝ) ^ 2 * ct := by simp [sq]; ring
  let Ab := (tabulate c_a fun o =>
    tabulateMatrix n fun i k => do tick; pure (charVec (Da_v i o) k)).eval oracle
  let Bb := (tabulate c_b fun r =>
    tabulateMatrix n fun k j => do tick; pure (charVec (Db_v j r) k)).eval oracle
  let finner (o : Fin c_a) : Fin c_b → Matrix (Fin n) (Fin n) (WithTop ℤ) →
      FreeM Q (Matrix (Fin n) (Fin n) (WithTop ℤ)) :=
    fun r C₂ => do
      let D ← bmm (Ab o) (Bb r)
      updateMatPassQ tick
        (fun i j =>
          if D i j then
            if h1 : (Da_v i o).Nonempty then
              if h2 : (Db_v j r).Nonempty then
                some (A i ((Da_v i o).min' h1) + B ((Db_v j r).min' h2) j)
              else none
            else none
          else none)
        C₂
  let fouter : Fin c_a → Matrix (Fin n) (Fin n) (WithTop ℤ) →
      FreeM Q (Matrix (Fin n) (Fin n) (WithTop ℤ)) :=
    fun o C₁ => foldFinM c_b (finner o) C₁
  have hfold : (foldFinM c_a fouter (Matrix.of fun _ _ => ⊤)).cost oracle weight ≤
      (c_a : ℝ) * ((c_b : ℝ) * (c_bmm * (n : ℝ) ^ omega + (n : ℝ) ^ 2 * ct)) := by
    have h := cost_foldFinM_le oracle weight c_a fouter
      ((c_b : ℝ) * (c_bmm * (n : ℝ) ^ omega + (n : ℝ) ^ 2 * ct))
      (fun o C₁ => by
        have hinner := cost_foldFinM_le oracle weight c_b (finner o)
          (c_bmm * (n : ℝ) ^ omega + (n : ℝ) ^ 2 * ct)
          (fun r C₂ => by
            dsimp only [finner]
            rw [FreeM.cost_bind]
            exact add_le_add (hbmm (Ab o) (Bb r))
              (cost_updateMatPassQ_le oracle weight tick htick _ C₂)) C₁
        simpa only [nsmul_eq_mul] using hinner) (Matrix.of fun _ _ => ⊤)
    simpa only [nsmul_eq_mul] using h
  have hca1 : (1 : ℝ) ≤ (c_a : ℝ) := by exact_mod_cast hca
  have hcb1 : (1 : ℝ) ≤ (c_b : ℝ) := by exact_mod_cast hcb
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ omega := by
    rw [← Real.rpow_natCast (n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num; linarith)
  have hsum : 3 * (c_a : ℝ) + 3 * (c_b : ℝ) + (c_a : ℝ) * (c_b : ℝ) ≤
      7 * (c_a : ℝ) * (c_b : ℝ) := by nlinarith
  have hmul : (3 * (c_a : ℝ) + 3 * (c_b : ℝ) + (c_a : ℝ) * (c_b : ℝ)) * (n : ℝ) ^ 2 * ct ≤
      7 * ct * (c_a : ℝ) * (c_b : ℝ) * (n : ℝ) ^ omega := by
    have h1 := mul_le_mul hsum hn2 (by positivity) (by positivity)
    nlinarith
  linarith

/-! ### Theorem 3 (`main.tex:817-842`): Hardness of Opposite-Monotone Matrix Product -/

/-- Maximum absolute value `M` of an entry in two `n × n` integer matrices `A`, `B`. -/
def matMaxAbs {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ((Finset.univ.sup fun p : Fin n × Fin n => max (A p.1 p.2).natAbs (B p.1 p.2).natAbs : ℕ) : ℤ)

/-- Entrywise bound `|A i j| ≤ matMaxAbs A B` and `|B i j| ≤ matMaxAbs A B`. -/
theorem abs_le_matMaxAbs {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    |A i j| ≤ matMaxAbs A B ∧ |B i j| ≤ matMaxAbs A B := by
  have h := Finset.le_sup
    (f := fun p : Fin n × Fin n => max (A p.1 p.2).natAbs (B p.1 p.2).natAbs)
    (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact ⟨Nat.cast_le.mpr ((le_max_left _ _).trans h),
    Nat.cast_le.mpr ((le_max_right _ _).trans h)⟩

/-- Shift `a'_{i,k} = a_{i,k} + 2 * k * M` (making every row non-decreasing). -/
def matShiftRowPos {n : ℕ} (M : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => A i k + 2 * (k.1 : ℤ) * M

/-- Shift `b'_{k,j} = b_{k,j} - 2 * k * M` (making every column non-increasing). -/
def matShiftColNeg {n : ℕ} (M : ℤ) (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun k j => B k j - 2 * (k.1 : ℤ) * M

/-- Shift `a''_{i,k} = a_{i,k} - 2 * k * M` (making every row non-increasing). -/
def matShiftRowNeg {n : ℕ} (M : ℤ) (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => A i k - 2 * (k.1 : ℤ) * M

/-- Shift `b''_{k,j} = b_{k,j} + 2 * k * M` (making every column non-decreasing). -/
def matShiftColPos {n : ℕ} (M : ℤ) (B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun k j => B k j + 2 * (k.1 : ℤ) * M

/-- Every row of `matShiftRowPos M A` is non-decreasing when `M ≥ max |A i k|`. -/
theorem monotone_row_matShiftRowPos {n : ℕ} {M : ℤ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hM : ∀ i k, |A i k| ≤ M) (i : Fin n) :
    Monotone (fun k => matShiftRowPos M A i k) := by
  intro k₁ k₂ hle
  simp only [matShiftRowPos, Matrix.of_apply]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have h1 := (abs_le.mp (hM i k₁)).2
    have h2 := (abs_le.mp (hM i k₂)).1
    have hM0 : 0 ≤ M := (abs_nonneg (A i k₁)).trans (hM i k₁)
    have hk : (k₁.1 : ℤ) + 1 ≤ (k₂.1 : ℤ) := by exact_mod_cast hlt
    nlinarith

/-- Every column of `matShiftColNeg M B` is non-increasing when `M ≥ max |B k j|`. -/
theorem antitone_col_matShiftColNeg {n : ℕ} {M : ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hM : ∀ k j, |B k j| ≤ M) (j : Fin n) :
    Antitone (fun k => matShiftColNeg M B k j) := by
  intro k₁ k₂ hle
  simp only [matShiftColNeg, Matrix.of_apply]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have h1 := (abs_le.mp (hM k₁ j)).1
    have h2 := (abs_le.mp (hM k₂ j)).2
    have hM0 : 0 ≤ M := (abs_nonneg (B k₁ j)).trans (hM k₁ j)
    have hk : (k₁.1 : ℤ) + 1 ≤ (k₂.1 : ℤ) := by exact_mod_cast hlt
    nlinarith

/-- Every row of `matShiftRowNeg M A` is non-increasing when `M ≥ max |A i k|`. -/
theorem antitone_row_matShiftRowNeg {n : ℕ} {M : ℤ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hM : ∀ i k, |A i k| ≤ M) (i : Fin n) :
    Antitone (fun k => matShiftRowNeg M A i k) := by
  intro k₁ k₂ hle
  simp only [matShiftRowNeg, Matrix.of_apply]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have h1 := (abs_le.mp (hM i k₁)).1
    have h2 := (abs_le.mp (hM i k₂)).2
    have hM0 : 0 ≤ M := (abs_nonneg (A i k₁)).trans (hM i k₁)
    have hk : (k₁.1 : ℤ) + 1 ≤ (k₂.1 : ℤ) := by exact_mod_cast hlt
    nlinarith

/-- Every column of `matShiftColPos M B` is non-decreasing when `M ≥ max |B k j|`. -/
theorem monotone_col_matShiftColPos {n : ℕ} {M : ℤ} {B : Matrix (Fin n) (Fin n) ℤ}
    (hM : ∀ k j, |B k j| ≤ M) (j : Fin n) :
    Monotone (fun k => matShiftColPos M B k j) := by
  intro k₁ k₂ hle
  simp only [matShiftColPos, Matrix.of_apply]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have h1 := (abs_le.mp (hM k₁ j)).2
    have h2 := (abs_le.mp (hM k₂ j)).1
    have hM0 : 0 ≤ M := (abs_nonneg (B k₁ j)).trans (hM k₁ j)
    have hk : (k₁.1 : ℤ) + 1 ≤ (k₂.1 : ℤ) := by exact_mod_cast hlt
    nlinarith

/-- **Theorem 3 identity (non-decreasing rows, non-increasing columns)** (`main.tex:817-842`):
the shifted matrices preserve the exact $(\min,+)$ matrix product. -/
theorem intMinPlusMatMul_shift_pos_neg {n : ℕ} (hn : 0 < n) (M : ℤ)
    (A B : Matrix (Fin n) (Fin n) ℤ) :
    intMinPlusMatMul hn (matShiftRowPos M A) (matShiftColNeg M B) = intMinPlusMatMul hn A B := by
  ext i j
  refine le_antisymm ?_ ?_
  · rw [le_intMinPlusMatMul_iff]
    intro k
    have h := intMinPlusMatMul_le hn (matShiftRowPos M A) (matShiftColNeg M B) i j k
    have hsum : matShiftRowPos M A i k + matShiftColNeg M B k j = A i k + B k j := by
      simp only [matShiftRowPos, matShiftColNeg, Matrix.of_apply]; ring
    linarith
  · rw [le_intMinPlusMatMul_iff]
    intro k
    have h := intMinPlusMatMul_le hn A B i j k
    simp only [matShiftRowPos, matShiftColNeg, Matrix.of_apply]
    linarith

/-- **Theorem 3 identity (non-increasing rows, non-decreasing columns)** (`main.tex:817-842`). -/
theorem intMinPlusMatMul_shift_neg_pos {n : ℕ} (hn : 0 < n) (M : ℤ)
    (A B : Matrix (Fin n) (Fin n) ℤ) :
    intMinPlusMatMul hn (matShiftRowNeg M A) (matShiftColPos M B) = intMinPlusMatMul hn A B := by
  ext i j
  refine le_antisymm ?_ ?_
  · rw [le_intMinPlusMatMul_iff]
    intro k
    have h := intMinPlusMatMul_le hn (matShiftRowNeg M A) (matShiftColPos M B) i j k
    have hsum : matShiftRowNeg M A i k + matShiftColPos M B k j = A i k + B k j := by
      simp only [matShiftRowNeg, matShiftColPos, Matrix.of_apply]; ring
    linarith
  · rw [le_intMinPlusMatMul_iff]
    intro k
    have h := intMinPlusMatMul_le hn A B i j k
    simp only [matShiftRowNeg, matShiftColPos, Matrix.of_apply]
    linarith

private theorem foldFin2_max_matMaxAbs {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    foldFin n (fun i cur₁ => foldFin n (fun j cur₂ => max cur₂ (max |A i j| |B i j|)) cur₁)
      (0 : ℤ) = matMaxAbs A B := by
  have heq : ∀ i j, max |A i j| |B i j| = ((max (A i j).natAbs (B i j).natAbs : ℕ) : ℤ) :=
    fun i j => by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Nat.cast_max]
  simp only [heq]
  have houter : ∀ (p : ℕ) (g : Fin p → Fin n → ℕ) {init : ℤ} (_ : 0 ≤ init),
      foldFin p (fun i c₁ => foldFin n (fun j c₂ => max c₂ (g i j : ℤ)) c₁) init =
        max init ((Finset.univ.sup fun i : Fin p => Finset.univ.sup fun j : Fin n => g i j : ℕ) :
          ℤ) := by
    intro p
    induction p with
    | zero => intro g init hinit; simp [hinit]
    | succ p ihp =>
      intro g init hinit
      simp only [foldFin_succ, foldFin_max_int_nat (g 0) hinit,
        ihp (fun i => g i.succ) (le_max_of_le_left hinit), Fin.univ_succ, Finset.sup_cons,
        Finset.sup_map, Nat.cast_max, max_assoc]
      rfl
  have hsup : (Finset.univ.sup fun i : Fin n => Finset.univ.sup fun j : Fin n =>
      max (A i j).natAbs (B i j).natAbs) =
      (Finset.univ.sup fun p : Fin n × Fin n => max (A p.1 p.2).natAbs (B p.1 p.2).natAbs) := by
    refine le_antisymm (Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_)
      (Finset.sup_le fun p _ => ?_)
    · exact Finset.le_sup
        (f := fun p : Fin n × Fin n => max (A p.1 p.2).natAbs (B p.1 p.2).natAbs)
        (Finset.mem_univ (i, j))
    · exact le_trans
        (Finset.le_sup (f := fun j : Fin n => max (A p.1 j).natAbs (B p.1 j).natAbs)
          (Finset.mem_univ p.2))
        (Finset.le_sup (f := fun i : Fin n => Finset.univ.sup fun j : Fin n =>
          max (A i j).natAbs (B i j).natAbs) (Finset.mem_univ p.1))
  rw [houter n _ le_rfl, hsup, matMaxAbs]
  exact max_eq_right (Nat.cast_nonneg _)

/-- **Theorem 3 `FreeM` reduction (`non-decreasing rows, non-increasing columns`)**
(`main.tex:817-842`): reduces arbitrary `n × n` $(\min,+)$ matrix product to a single call to a
solver for `(non-decreasing rows, non-increasing columns)` plus `3 * n²` elementary ticks. -/
def minPlusViaOppositeMonotoneMat {Q : Type → Type} {n : ℕ} (tick : FreeM Q Unit)
    (solver : Matrix (Fin n) (Fin n) ℤ → Matrix (Fin n) (Fin n) ℤ →
      FreeM Q (Matrix (Fin n) (Fin n) ℤ))
    (A B : Matrix (Fin n) (Fin n) ℤ) : FreeM Q (Matrix (Fin n) (Fin n) ℤ) := do
  let M ← foldFinM n
    (fun i cur₁ =>
      foldFinM n (fun j cur₂ => do tick; pure (max cur₂ (max |A i j| |B i j|))) cur₁)
    (0 : ℤ)
  let A' ← tabulateMatrix n fun i k => do tick; pure (A i k + 2 * (k.1 : ℤ) * M)
  let B' ← tabulateMatrix n fun k j => do tick; pure (B k j - 2 * (k.1 : ℤ) * M)
  solver A' B'

/-- **Theorem 3 `FreeM` reduction (`non-increasing rows, non-decreasing columns`)**. -/
def minPlusViaOppositeMonotoneMatSymm {Q : Type → Type} {n : ℕ} (tick : FreeM Q Unit)
    (solver : Matrix (Fin n) (Fin n) ℤ → Matrix (Fin n) (Fin n) ℤ →
      FreeM Q (Matrix (Fin n) (Fin n) ℤ))
    (A B : Matrix (Fin n) (Fin n) ℤ) : FreeM Q (Matrix (Fin n) (Fin n) ℤ) := do
  let M ← foldFinM n
    (fun i cur₁ =>
      foldFinM n (fun j cur₂ => do tick; pure (max cur₂ (max |A i j| |B i j|))) cur₁)
    (0 : ℤ)
  let A' ← tabulateMatrix n fun i k => do tick; pure (A i k - 2 * (k.1 : ℤ) * M)
  let B' ← tabulateMatrix n fun k j => do tick; pure (B k j + 2 * (k.1 : ℤ) * M)
  solver A' B'

private theorem cost_matMaxAbs_fold_le {Q : Type → Type} {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct : ℝ} (htick : tick.cost oracle weight ≤ ct)
    (A B : Matrix (Fin n) (Fin n) ℤ) :
    (foldFinM n
      (fun i cur₁ =>
        foldFinM n (fun j cur₂ => do tick; pure (max cur₂ (max |A i j| |B i j|))) cur₁)
      (0 : ℤ)).cost oracle weight ≤ (n : ℝ) ^ 2 * ct := by
  let finner (i : Fin n) : Fin n → ℤ → FreeM Q ℤ :=
    fun j cur₂ => do tick; pure (max cur₂ (max |A i j| |B i j|))
  let fouter : Fin n → ℤ → FreeM Q ℤ := fun i cur₁ => foldFinM n (finner i) cur₁
  have h := cost_foldFinM_le oracle weight n fouter ((n : ℝ) * ct)
    (fun i cur₁ => by
      have hi := cost_foldFinM_le oracle weight n (finner i) ct
        (fun _ _ => by dsimp only [finner]; simpa [FreeM.cost_bind, FreeM.cost_pure] using htick)
        cur₁
      simpa only [nsmul_eq_mul] using hi) (0 : ℤ)
  exact h.trans_eq (by simp [nsmul_eq_mul, sq]; ring)

/-- **Theorem 3 correctness & cost**: any `τ`-cost solver for `(non-decreasing rows,
non-increasing columns)` $(\min,+)$ matrix product solves general $(\min,+)$ matrix product
in `τ + 3 * n² * ct` operations. -/
theorem eval_and_cost_minPlusViaOppositeMonotoneMat {Q : Type → Type} {n : ℕ} (hn : 0 < n)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct τ : ℝ} (htick : tick.cost oracle weight ≤ ct)
    {solver : Matrix (Fin n) (Fin n) ℤ → Matrix (Fin n) (Fin n) ℤ →
      FreeM Q (Matrix (Fin n) (Fin n) ℤ)}
    (hsolver : ∀ A' B',
      (∀ i, Monotone (fun k => A' i k)) →
      (∀ j, Antitone (fun k => B' k j)) →
      (solver A' B').eval oracle = intMinPlusMatMul hn A' B')
    (hcost : ∀ A' B', (solver A' B').cost oracle weight ≤ τ)
    (A B : Matrix (Fin n) (Fin n) ℤ) :
    (minPlusViaOppositeMonotoneMat tick solver A B).eval oracle = intMinPlusMatMul hn A B ∧
    (minPlusViaOppositeMonotoneMat tick solver A B).cost oracle weight ≤
      τ + 3 * (n : ℝ) ^ 2 * ct := by
  let Mprog := foldFinM n
    (fun i cur₁ =>
      foldFinM n (fun j cur₂ => do tick; pure (max cur₂ (max |A i j| |B i j|))) cur₁)
    (0 : ℤ)
  have hM_eq : Mprog.eval oracle = matMaxAbs A B := by
    dsimp only [Mprog]
    rw [eval_foldFinM oracle n _ _
      (fun i cur₁ => eval_foldFinM oracle n _ _
        (fun j cur₂ => by simp only [FreeM.eval_bind, FreeM.eval_pure]; rfl) cur₁) (0 : ℤ)]
    exact foldFin2_max_matMaxAbs A B
  constructor
  · simp only [minPlusViaOppositeMonotoneMat, FreeM.eval_bind, eval_tabulateMatrix, FreeM.eval_pure]
    change (solver (Matrix.of fun i k => A i k + 2 * (k.1 : ℤ) * Mprog.eval oracle)
      (Matrix.of fun k j => B k j - 2 * (k.1 : ℤ) * Mprog.eval oracle)).eval oracle =
      intMinPlusMatMul hn A B
    rw [hM_eq]
    change (solver (matShiftRowPos (matMaxAbs A B) A) (matShiftColNeg (matMaxAbs A B) B)).eval
      oracle = intMinPlusMatMul hn A B
    rw [hsolver _ _ (monotone_row_matShiftRowPos fun i k => (abs_le_matMaxAbs A B i k).1)
      (antitone_col_matShiftColNeg fun k j => (abs_le_matMaxAbs A B k j).2)]
    exact intMinPlusMatMul_shift_pos_neg hn (matMaxAbs A B) A B
  · rw [minPlusViaOppositeMonotoneMat, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind]
    simp only [cost_tabulateMatrix]
    have hMcost := cost_matMaxAbs_fold_le oracle weight tick htick A B
    let Mval := Mprog.eval oracle
    have hAcost : ∑ _i : Fin n, ∑ _k : Fin n,
        (do tick; pure (A _i _k + 2 * (_k.1 : ℤ) * Mval)).cost oracle weight ≤
          (n : ℝ) ^ 2 * ct := by
      calc _ ≤ ∑ _i : Fin n, ∑ _k : Fin n, ct :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
              simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
        _ = (n : ℝ) ^ 2 * ct := by simp [sq]; ring
    have hBcost : ∑ _k : Fin n, ∑ _j : Fin n,
        (do tick; pure (B _k _j - 2 * (_k.1 : ℤ) * Mval)).cost oracle weight ≤
          (n : ℝ) ^ 2 * ct := by
      calc _ ≤ ∑ _k : Fin n, ∑ _j : Fin n, ct :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
              simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
        _ = (n : ℝ) ^ 2 * ct := by simp [sq]; ring
    let A'_v := (tabulateMatrix n fun i k => do tick; pure (A i k + 2 * (k.1 : ℤ) * Mval)).eval
      oracle
    let B'_v := (tabulateMatrix n fun k j => do tick; pure (B k j - 2 * (k.1 : ℤ) * Mval)).eval
      oracle
    have hscost := hcost A'_v B'_v
    linarith

/-- **Theorem 3 symmetric correctness & cost**: any `τ`-cost solver for `(non-increasing rows,
non-decreasing columns)` $(\min,+)$ matrix product solves general $(\min,+)$ matrix product
in `τ + 3 * n² * ct` operations. -/
theorem eval_and_cost_minPlusViaOppositeMonotoneMatSymm {Q : Type → Type} {n : ℕ} (hn : 0 < n)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct τ : ℝ} (htick : tick.cost oracle weight ≤ ct)
    {solver : Matrix (Fin n) (Fin n) ℤ → Matrix (Fin n) (Fin n) ℤ →
      FreeM Q (Matrix (Fin n) (Fin n) ℤ)}
    (hsolver : ∀ A' B',
      (∀ i, Antitone (fun k => A' i k)) →
      (∀ j, Monotone (fun k => B' k j)) →
      (solver A' B').eval oracle = intMinPlusMatMul hn A' B')
    (hcost : ∀ A' B', (solver A' B').cost oracle weight ≤ τ)
    (A B : Matrix (Fin n) (Fin n) ℤ) :
    (minPlusViaOppositeMonotoneMatSymm tick solver A B).eval oracle = intMinPlusMatMul hn A B ∧
    (minPlusViaOppositeMonotoneMatSymm tick solver A B).cost oracle weight ≤
      τ + 3 * (n : ℝ) ^ 2 * ct := by
  let Mprog := foldFinM n
    (fun i cur₁ =>
      foldFinM n (fun j cur₂ => do tick; pure (max cur₂ (max |A i j| |B i j|))) cur₁)
    (0 : ℤ)
  have hM_eq : Mprog.eval oracle = matMaxAbs A B := by
    dsimp only [Mprog]
    rw [eval_foldFinM oracle n _ _
      (fun i cur₁ => eval_foldFinM oracle n _ _
        (fun j cur₂ => by simp only [FreeM.eval_bind, FreeM.eval_pure]; rfl) cur₁) (0 : ℤ)]
    exact foldFin2_max_matMaxAbs A B
  constructor
  · simp only [minPlusViaOppositeMonotoneMatSymm, FreeM.eval_bind, eval_tabulateMatrix,
      FreeM.eval_pure]
    change (solver (Matrix.of fun i k => A i k - 2 * (k.1 : ℤ) * Mprog.eval oracle)
      (Matrix.of fun k j => B k j + 2 * (k.1 : ℤ) * Mprog.eval oracle)).eval oracle =
      intMinPlusMatMul hn A B
    rw [hM_eq]
    change (solver (matShiftRowNeg (matMaxAbs A B) A) (matShiftColPos (matMaxAbs A B) B)).eval
      oracle = intMinPlusMatMul hn A B
    rw [hsolver _ _ (antitone_row_matShiftRowNeg fun i k => (abs_le_matMaxAbs A B i k).1)
      (monotone_col_matShiftColPos fun k j => (abs_le_matMaxAbs A B k j).2)]
    exact intMinPlusMatMul_shift_neg_pos hn (matMaxAbs A B) A B
  · rw [minPlusViaOppositeMonotoneMatSymm, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind]
    simp only [cost_tabulateMatrix]
    have hMcost := cost_matMaxAbs_fold_le oracle weight tick htick A B
    let Mval := Mprog.eval oracle
    have hAcost : ∑ _i : Fin n, ∑ _k : Fin n,
        (do tick; pure (A _i _k - 2 * (_k.1 : ℤ) * Mval)).cost oracle weight ≤
          (n : ℝ) ^ 2 * ct := by
      calc _ ≤ ∑ _i : Fin n, ∑ _k : Fin n, ct :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
              simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
        _ = (n : ℝ) ^ 2 * ct := by simp [sq]; ring
    have hBcost : ∑ _k : Fin n, ∑ _j : Fin n,
        (do tick; pure (B _k _j + 2 * (_k.1 : ℤ) * Mval)).cost oracle weight ≤
          (n : ℝ) ^ 2 * ct := by
      calc _ ≤ ∑ _k : Fin n, ∑ _j : Fin n, ct :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
              simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
        _ = (n : ℝ) ^ 2 * ct := by simp [sq]; ring
    let A'_v := (tabulateMatrix n fun i k => do tick; pure (A i k - 2 * (k.1 : ℤ) * Mval)).eval
      oracle
    let B'_v := (tabulateMatrix n fun k j => do tick; pure (B k j + 2 * (k.1 : ℤ) * Mval)).eval
      oracle
    have hscost := hcost A'_v B'_v
    linarith

/-! ### Joint Non-Vacuity Witness for Section 3 Theorems -/

/-- Concrete naive minimum-witness BMM `FreeM` program on `UnitStep` (used as a 0-axiom
non-degenerate witness for Theorem 1, Theorem 2, and Corollary 1). -/
def naiveMinWitnessMatQ {n : ℕ} (A B : Matrix (Fin n) (Fin n) Bool) :
    FreeM UnitStep (Matrix (Fin n) (Fin n) (Option (Fin n))) :=
  tabulateMatrix n fun i j =>
    foldFinM n
      (fun k cur => do UnitStep.doTick; pure (if cur.isNone && A i k && B k j then some k else cur))
      none

/-- Concrete naive maximum-witness BMM `FreeM` program on `UnitStep`. -/
def naiveMaxWitnessMatQ {n : ℕ} (A B : Matrix (Fin n) (Fin n) Bool) :
    FreeM UnitStep (Matrix (Fin n) (Fin n) (Option (Fin n))) :=
  tabulateMatrix n fun i j =>
    foldFinM n
      (fun k cur => do
        UnitStep.doTick
        pure (if cur.isNone && A i k.rev && B k.rev j then some k.rev else cur))
      none

/-- Unconditional non-degenerate joint-hypothesis witness for Section 3 (`n = 6`, Example 1
matrices, non-constant rows/columns, proving `algo1` evaluates to the exact $(\min,+)$ matrix
product with finite cost). -/
theorem section3_nonvacuity_witness :
    ∃ (A B : Matrix (Fin 6) (Fin 6) ℤ),
      (∀ i, IsNonDecrDecomp (fun k => A i k) example1RowDecomp) ∧
      (∀ j, IsNonDecrDecomp (fun k => B k j) example1ColDecomp) ∧
      (algo1 UnitStep.doTick naiveMinWitnessMatQ A B (fun _ => example1RowDecomp)
        (fun _ => example1ColDecomp)).eval UnitStep.honest =
        Matrix.of fun i j =>
          WithTop.some (intMinPlusMatMul (by decide : 0 < 6) A B i j) := by
  refine ⟨Matrix.of fun _ k => example1Row k, Matrix.of fun k _ => example1Col k,
    fun _ => example1_verified.1, fun _ => example1_verified.2.1, ?_⟩
  refine eval_algo1_nondecr (by decide : 0 < 6) UnitStep.honest UnitStep.doTick
    (fun X Y => ?_) _ _ (fun _ => example1_verified.1) (fun _ => example1_verified.2.1)
  intro i j
  simp only [naiveMinWitnessMatQ, eval_tabulateMatrix, Matrix.of_apply]
  rw [eval_foldFinM UnitStep.honest 6 _ _
    (fun _ _ => by simp only [FreeM.eval_bind, FreeM.eval_pure]; rfl) none]
  have heq : foldFin 6 (fun k cur => if cur.isNone && X i k && Y k j then some k else cur) none =
      firstSomeFin (fun k => X i k && Y k j) := by
    simpa [Bool.and_assoc] using foldFin_firstSome (fun k => X i k && Y k j) none
  rw [heq]
  constructor
  · rw [firstSomeFin_eq_none_iff]
    simp [isMatWitness_iff]
  · intro k hk
    obtain ⟨h1, h2⟩ := firstSomeFin_eq_some_spec hk
    simp only [Bool.and_eq_true] at h1
    exact ⟨(isMatWitness_iff _ _ _ _ _).mpr h1,
      fun k' hk' => h2 k' (by simp [(isMatWitness_iff _ _ _ _ _).mp hk'])⟩

end Papers.arxiv_2309_01136
