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

public import Papers.arxiv_2309_01136.Convolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fact 5: Bounded-Distinct-Values $(\min,+)$ Matrix Product (`arXiv:2309.01136`)

This module formalizes Fact 5 (`\label{fac: 4}`, `main.tex:401-409`; Chan 2010, Theorem 3.2):
given two `n × n` integer matrices `A` and `B` where the entries of one of the matrices range over
at most `c` distinct integers, the $(\min,+)$ matrix product of `A` and `B` can be computed in
$O(c n^{(3 + \omega) / 2})$ operations (specifically $O(c n^{2.688})$ for $\omega = 2.376$).

## Main definitions

* `HasMatrixDistinctValueBound`: global distinct-entry bound `|{M i j}| ≤ c` on a matrix `M`.
* `chanBoundedMinPlusMat`, `chanBoundedMinPlusMatLeft`: Chan's sorted-row-group reduction to square
  Boolean matrix multiplication when `B` (respectively `A`) has bounded distinct values.

## Main results

* `eval_chanBoundedMinPlusMat`, `eval_chanBoundedMinPlusMatLeft`: exact $(\min,+)$ matrix product
  correctness (under per-column/per-row or global `≤ c` distinct-value bounds).
* `cost_chanBoundedMinPlusMat_le_rpow`, `cost_chanBoundedMinPlusMatLeft_le_rpow`,
  `cost_chanBoundedMinPlusMat_2688`: $O(c n^{(3 + \omega) / 2})$ and $O(c n^{2.688})$ operation
  bounds.
-/

public section

namespace Papers.arxiv_2309_01136

open Cslib Cslib.FreeM Cslib.Query
open scoped Matrix

/-- The entries of `M : Matrix (Fin n) (Fin n) ℤ` range over at most `c` distinct integers. -/
def HasMatrixDistinctValueBound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (c : ℕ) : Prop :=
  ((Finset.univ : Finset (Fin n × Fin n)).image fun p => M p.1 p.2).card ≤ c

/-- Global matrix distinct-value bound `HasMatrixDistinctValueBound M c` implies per-column
`HasDistinctValueBound` for every column `j`. -/
theorem HasMatrixDistinctValueBound.col {n c : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : HasMatrixDistinctValueBound M c) (j : Fin n) :
    HasDistinctValueBound (fun k => M k j) c := by
  refine (Finset.card_le_card ?_).trans hM
  intro v hv
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, rfl⟩

/-- `HasMatrixDistinctValueBound` is preserved under matrix transposition. -/
theorem HasMatrixDistinctValueBound.transpose {n c : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : HasMatrixDistinctValueBound M c) :
    HasMatrixDistinctValueBound Mᵀ c := by
  refine (Finset.card_le_card ?_).trans hM
  intro v hv
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hv
  exact Finset.mem_image.mpr ⟨(p.2, p.1), Finset.mem_univ _, rfl⟩

/-- Elementary bound `⌈log₂ n⌉ ≤ 2 ⌊√n⌋` for all `n : ℕ` (used to absorb row-sorting cost
`n² ⌈log₂ n⌉ ≤ 2 n^(5/2) ≤ 2 n^((3 + ω)/2)` for `ω ≥ 2`). -/
private theorem clog_two_le_two_sqrt (n : ℕ) : Nat.clog 2 n ≤ 2 * Nat.sqrt n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 13
    · by_cases h1 : n ≤ 1
      · rcases n with _ | _ | _ <;> simp at h1 ⊢
      · by_cases h3 : n ≤ 3
        · have hpow : n ≤ 2 ^ 2 := by omega
          have hc1 := Nat.clog_le_of_le_pow hpow
          have hs1 : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
          omega
        · by_cases h8 : n ≤ 8
          · have hpow : n ≤ 2 ^ 3 := by omega
            have hc1 := Nat.clog_le_of_le_pow hpow
            have hs1 : 2 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
            omega
          · have hpow : n ≤ 2 ^ 4 := by omega
            have hc1 := Nat.clog_le_of_le_pow hpow
            have hs1 : 3 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
            omega
    · push Not at hn
      set m := (n + 3) / 4
      have hm_lt : m < n := by omega
      have hm_ge4 : 4 ≤ m := by omega
      have hn_le : n ≤ 4 * m := by omega
      have hs_ge2 : 2 ≤ Nat.sqrt m := by
        rw [Nat.le_sqrt]
        omega
      have hs_sq : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
      have h4sq : 4 * (Nat.sqrt m * Nat.sqrt m) ≤ n + 3 := by omega
      have hsucc_sq : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ n := by nlinarith
      have hsqrt_step : Nat.sqrt m + 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr hsucc_sq
      have hclog_4m : Nat.clog 2 (4 * m) = Nat.clog 2 m + 2 := by
        have h1 : 4 * m = 2 * (2 * m) := by ring
        rw [h1, Nat.clog_of_two_le one_lt_two (by omega),
          show (2 * (2 * m) + 2 - 1) / 2 = 2 * m by omega,
          Nat.clog_of_two_le one_lt_two (by omega),
          show (2 * m + 2 - 1) / 2 = m by omega]
      calc Nat.clog 2 n ≤ Nat.clog 2 (4 * m) := Nat.clog_mono_right 2 hn_le
        _ = Nat.clog 2 m + 2 := hclog_4m
        _ ≤ 2 * Nat.sqrt m + 2 := Nat.add_le_add_right (ih m hm_lt) 2
        _ = 2 * (Nat.sqrt m + 1) := by ring
        _ ≤ 2 * Nat.sqrt n := Nat.mul_le_mul_left 2 hsqrt_step

/-- **Fact 5 algorithm (`B` bounded, Chan 2010 Theorem 3.2)** (`\label{fac: 4}`,
`main.tex:401-409`): sorts each row of `A` into `g = blockCount n ℓ` groups of size `≤ ℓ`,
decomposes each column of `B` into `c` uniform classes, runs `c * g` square `n × n` Boolean matrix
multiplications, and scans only the minimum active group for each `(i, j)`. -/
def chanBoundedMinPlusMat {Q : Type → Type} {n c : ℕ} (ℓ : ℕ) (tick : FreeM Q Unit)
    (bmm : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool))
    (A B : Matrix (Fin n) (Fin n) ℤ) : FreeM Q (Matrix (Fin n) (Fin n) (WithTop ℤ)) := do
  let g := blockCount n ℓ
  let sortedRows ← tabulate n fun i =>
    liftUnitStep tick
      (List.mergeSortM (List.finRange n)
        (fun p q => do UnitStep.doTick; pure (decide (A i p ≤ A i q))))
  let G : Fin n → Fin g → Finset (Fin n) := fun i => sortedGroupsOfList ℓ (sortedRows i)
  let Db ← tabulate n fun j => uniformDecompQ tick c (fun k => B k j)
  let A_bool ← tabulate g fun b =>
    tabulateMatrix n fun i k => do tick; pure (charVec (G i b) k)
  let B_bool ← tabulate c fun r =>
    tabulateMatrix n fun k j => do tick; pure (charVec (Db j r) k)
  foldFinM c
    (fun r C₁ => do
      let D ← tabulate g fun b => bmm (A_bool b) (B_bool r)
      tabulateMatrix n fun i j => do
        let bi ← foldFinM g
          (fun b cur => do tick; pure (if cur.isNone && D b i j then some b else cur))
          none
        match bi with
        | none => pure (C₁ i j)
        | some b =>
          let best ← foldFinM ℓ
            (fun t cur => do
              tick
              match (sortedRows i)[b.1 * ℓ + t.1]? with
              | none => pure cur
              | some k =>
                if B_bool r k j then
                  pure (match cur with
                    | none => some (A i k + B k j)
                    | some v => some (min v (A i k + B k j)))
                else pure cur)
            none
          pure (match best with | none => C₁ i j | some v => min (C₁ i j) (WithTop.some v)))
    (Matrix.of fun _ _ => ⊤)

/-- **Fact 5 algorithm (`A` bounded, Chan 2010 Theorem 3.2)** (`\label{fac: 4}`,
`main.tex:401-409`): reduces to `chanBoundedMinPlusMat` via `(A ⋆ B)ᵀ = Bᵀ ⋆ Aᵀ`. -/
def chanBoundedMinPlusMatLeft {Q : Type → Type} {n c : ℕ} (ℓ : ℕ) (tick : FreeM Q Unit)
    (bmm : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool))
    (A B : Matrix (Fin n) (Fin n) ℤ) : FreeM Q (Matrix (Fin n) (Fin n) (WithTop ℤ)) :=
  Matrix.transpose <$> chanBoundedMinPlusMat (c := c) ℓ tick bmm Bᵀ Aᵀ

/-- **Fact 5 correctness (`B` column-bounded)** (`\label{fac: 4}`, `main.tex:401-409`). -/
theorem eval_chanBoundedMinPlusMat_col {Q : Type → Type} {n c ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ)
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {bmm : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool)}
    (hbmm : ∀ X Y, (bmm X Y).eval oracle = boolMatMul X Y)
    (A B : Matrix (Fin n) (Fin n) ℤ)
    (hB : ∀ j, HasDistinctValueBound (fun k => B k j) c) :
    (chanBoundedMinPlusMat (c := c) ℓ tick bmm A B).eval oracle =
      Matrix.of fun i j => WithTop.some (intMinPlusMatMul hn A B i j) := by
  classical
  set g := blockCount n ℓ
  let sortedRows : Fin n → List (Fin n) := fun i =>
    (List.finRange n).mergeSort (fun p q => decide (A i p ≤ A i q))
  let G : Fin n → Fin g → Finset (Fin n) := fun i => sortedGroupsOfList ℓ (sortedRows i)
  let Db : Fin n → Fin c → Finset (Fin n) := fun j => uniformDecompPure c (fun k => B k j)
  have hDb : ∀ j, IsUniformDecomp (fun k => B k j) (Db j) :=
    fun j => uniformDecompPure_spec (hB j)
  have hG : ∀ i, IsSortedGroupDecomp (fun k => A i k) (G i) ℓ :=
    fun i => isSortedGroupDecomp_sortedGroupsOfList hn hℓ (fun k => A i k)
  let scanVal (r : Fin c) (i j : Fin n) (b : Fin g) : Option ℤ :=
    foldFin ℓ
      (fun t cur =>
        match (sortedRows i)[b.1 * ℓ + t.1]? with
        | none => cur
        | some k =>
          if charVec (Db j r) k then
            match cur with
            | none => some (A i k + B k j)
            | some v => some (min v (A i k + B k j))
          else cur)
      none
  let stepOpt (r : Fin c) (i j : Fin n) : Option ℤ :=
    match firstSomeFin (fun b : Fin g =>
        boolMatMul (charMatrixRows G b) (charMatrixCols Db r) i j) with
    | none => none
    | some b => scanVal r i j b
  have heval_fold : (chanBoundedMinPlusMat (c := c) ℓ tick bmm A B).eval oracle =
      foldFin c (fun r C₁ => Matrix.of (updateMatWithOption (stepOpt r) C₁))
        (Matrix.of fun _ _ => ⊤) := by
    simp only [chanBoundedMinPlusMat, FreeM.eval_bind, eval_tabulate, eval_tabulateMatrix,
      eval_liftUnitStep, eval_mergeSortM, eval_uniformDecompQ, FreeM.eval_pure]
    refine eval_foldFinM oracle c _ _ (fun r C₁ => ?_) _
    simp only [FreeM.eval_bind, eval_tabulate, eval_tabulateMatrix, hbmm]
    ext i j
    simp only [Matrix.of_apply]
    have hmat : ∀ b : Fin g,
        boolMatMul (Matrix.of fun i' k => charVec (G i' b) k)
          (Matrix.of fun k j' => charVec (Db j' r) k) =
        boolMatMul (charMatrixRows G b) (charMatrixCols Db r) := fun b => by
      have hL : (Matrix.of fun i' k => charVec (G i' b) k) = charMatrixRows G b := by
        ext i' k'; simp only [Matrix.of_apply, charMatrixRows_apply]
      have hR : (Matrix.of fun k j' => charVec (Db j' r) k) = charMatrixCols Db r := by
        ext k' j'; simp only [Matrix.of_apply, charMatrixCols_apply]
      rw [hL, hR]
    rw [eval_foldFinM oracle g _
      (fun b (cur : Option (Fin g)) =>
        if cur.isNone && boolMatMul (charMatrixRows G b) (charMatrixCols Db r) i j
        then some b else cur)
      (fun b cur => by
        simp only [FreeM.eval_bind]
        rw [hmat b]
        rfl)
      none, foldFin_firstSome, updateMatWithOption_eq_match]
    cases hf : firstSomeFin (fun b : Fin g =>
        boolMatMul (charMatrixRows G b) (charMatrixCols Db r) i j) with
    | none => dsimp only [stepOpt]; rw [hf]; rfl
    | some b =>
      dsimp only [stepOpt]
      rw [hf, FreeM.eval_bind, eval_foldFinM oracle ℓ _
        (fun t cur =>
          match (sortedRows i)[b.1 * ℓ + t.1]? with
          | none => cur
          | some k =>
            if charVec (Db j r) k then
              match cur with
              | none => some (A i k + B k j)
              | some v => some (min v (A i k + B k j))
            else cur)
        (fun t cur => by
          simp only [FreeM.eval_bind]
          cases (sortedRows i)[b.1 * ℓ + t.1]? with
          | none => rfl
          | some k =>
            dsimp only [Db]
            have hite : ∀ (bv : Bool) (x y : Option ℤ),
                (if bv = true then pure x else pure y : FreeM Q (Option ℤ)).eval oracle =
                if bv = true then x else y := fun bv _ _ => by cases bv <;> rfl
            exact hite _ _ _)
        none]
      rfl
  rw [heval_fold]
  ext i j
  simp only [Matrix.of_apply]
  have hmat_fold : ∀ (m : ℕ) (H : Fin m → Fin n → Fin n → Option ℤ)
      (C₀ : Matrix (Fin n) (Fin n) (WithTop ℤ)),
      (foldFin m (fun r C₁ => Matrix.of (updateMatWithOption (H r) C₁)) C₀) i j =
      foldFin m (fun r v =>
        match H r i j with | none => v | some x => min v (WithTop.some x)) (C₀ i j) := by
    intro m
    induction m with
    | zero => intros; simp only [foldFin_zero]
    | succ m ih =>
      intro H C₀
      simp only [foldFin_succ]
      rw [ih]
      simp only [Matrix.of_apply]
      exact congrArg
        (foldFin m fun r v =>
          match H r.succ i j with | none => v | some x => min v (WithTop.some x))
        (updateMatWithOption_eq_match (H 0) C₀ i j)
  rw [hmat_fold]
  simp only [Matrix.of_apply]
  have hscan_spec : ∀ (r : Fin c) (b : Fin g),
      (∀ x, scanVal r i j b = some x →
        ∃ k : Fin n, k ∈ G i b ∧ k ∈ Db j r ∧ x = A i k + B k j) ∧
      (∀ k : Fin n, k ∈ G i b → k ∈ Db j r →
        ∃ x, scanVal r i j b = some x ∧ x ≤ A i k + B k j) := by
    intro r b
    let ft : Fin ℓ → Option ℤ := fun t =>
      match (sortedRows i)[b.1 * ℓ + t.1]? with
      | none => none
      | some k => if charVec (Db j r) k then some (A i k + B k j) else none
    have hstep_eq : scanVal r i j b =
        foldFin ℓ (fun t cur =>
          match ft t with
          | none => cur
          | some w => match cur with | none => some w | some v => some (min v w)) none := by
      dsimp only [scanVal, ft]
      congr 1; funext t cur
      cases (sortedRows i)[b.1 * ℓ + t.1]? with
      | none => rfl
      | some k => dsimp only; cases charVec (Db j r) k <;> rfl
    obtain ⟨h1, _, h3⟩ := foldFin_option_min_spec ft none
    rw [hstep_eq]
    constructor
    · intro x hx
      rcases h1 x hx with hnone | ⟨t, ht⟩
      · cases hnone
      · dsimp only [ft] at ht
        cases hget : (sortedRows i)[b.1 * ℓ + t.1]? with
        | none => simp [hget] at ht
        | some k =>
          rw [hget] at ht
          by_cases hkr : charVec (Db j r) k = true
          · simp only [hkr, ↓reduceIte, Option.some.injEq] at ht
            exact ⟨k, mem_sortedGroupsOfList_of_getElem? hget, by simpa using hkr, ht.symm⟩
          · simp [hkr] at ht
    · intro k hkG hkB
      obtain ⟨t, hget⟩ := exists_getElem?_of_mem_sortedGroupsOfList hkG
      have hft : ft t = some (A i k + B k j) := by
        dsimp only [ft]; rw [hget]; simp [hkB]
      exact h3 t _ hft
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := exists_eq_intMinPlusMatMul hn A B i j
    obtain ⟨r, hkr⟩ := (hDb j).1 k
    obtain ⟨b, hkb⟩ := (hG i).1 k
    have hhit : boolMatMul (charMatrixRows G b) (charMatrixCols Db r) i j = true := by
      rw [boolMatMul_eq_true_iff]
      exact ⟨k, by simp [hkb], by simp [hkr]⟩
    cases hf : firstSomeFin (fun b : Fin g =>
        boolMatMul (charMatrixRows G b) (charMatrixCols Db r) i j) with
    | none =>
      have := (firstSomeFin_eq_none_iff _).mp hf b
      rw [hhit] at this; exact Bool.noConfusion this
    | some m =>
      obtain ⟨hdm, hm_min⟩ := firstSomeFin_eq_some_spec hf
      rw [boolMatMul_eq_true_iff] at hdm
      obtain ⟨k₁, hk₁G, hk₁B⟩ := hdm
      simp only [charMatrixRows_apply, charMatrixCols_apply, charVec_eq_true_iff] at hk₁G hk₁B
      obtain ⟨x, hx_eq, _⟩ := (hscan_spec r m).2 k₁ hk₁G hk₁B
      obtain ⟨k₀, hk₀G, hk₀B, hx_val⟩ := (hscan_spec r m).1 x hx_eq
      have hk₀_le : A i k₀ + B k₀ j ≤ A i k + B k j := by
        rcases eq_or_lt_of_le (hm_min b hhit) with rfl | hlt
        · obtain ⟨x', hx'_eq, hx'_le⟩ := (hscan_spec r m).2 k hkb hkr
          rw [hx_eq] at hx'_eq
          have := Option.some.inj hx'_eq
          linarith
        · obtain ⟨x₁, hx₁_eq, hx₁_le⟩ := (hscan_spec r m).2 k₁ hk₁G hk₁B
          rw [hx_eq] at hx₁_eq
          have hx₁ := Option.some.inj hx₁_eq
          have ha_le : A i k₁ ≤ A i k := (hG i).2.2 hlt hk₁G hkb
          have hb_eq : B k₁ j = B k j := (hDb j).2 r hk₁B hkr
          linarith
      have hstep : stepOpt r i j = some x := by simp [stepOpt, hf, hx_eq]
      exact (foldFin_min_le_of_some (fun r => stepOpt r i j) _ hstep).trans
        (WithTop.coe_le_coe.mpr (by rw [hx_val, ← hk]; exact hk₀_le))
  · refine le_foldFin_min (fun r => stepOpt r i j) ⊤ _ le_top fun r x hx => ?_
    dsimp only [stepOpt] at hx
    cases hf : firstSomeFin (fun b : Fin g =>
        boolMatMul (charMatrixRows G b) (charMatrixCols Db r) i j) with
    | none => simp [hf] at hx
    | some b =>
      rw [hf] at hx
      obtain ⟨k, _, _, hxeq⟩ := (hscan_spec r b).1 x hx
      rw [hxeq]
      exact WithTop.coe_le_coe.mpr (intMinPlusMatMul_le hn A B i j k)

/-- **Fact 5 correctness (`B` globally bounded)** (`\label{fac: 4}`, `main.tex:401-409`). -/
theorem eval_chanBoundedMinPlusMat {Q : Type → Type} {n c ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ)
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {bmm : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool)}
    (hbmm : ∀ X Y, (bmm X Y).eval oracle = boolMatMul X Y)
    (A B : Matrix (Fin n) (Fin n) ℤ) (hB : HasMatrixDistinctValueBound B c) :
    (chanBoundedMinPlusMat (c := c) ℓ tick bmm A B).eval oracle =
      Matrix.of fun i j => WithTop.some (intMinPlusMatMul hn A B i j) :=
  eval_chanBoundedMinPlusMat_col hn hℓ oracle tick hbmm A B hB.col

/-- **Fact 5 correctness (`A` globally bounded)** (`\label{fac: 4}`, `main.tex:401-409`). -/
theorem eval_chanBoundedMinPlusMatLeft {Q : Type → Type} {n c ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ)
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {bmm : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool)}
    (hbmm : ∀ X Y, (bmm X Y).eval oracle = boolMatMul X Y)
    (A B : Matrix (Fin n) (Fin n) ℤ) (hA : HasMatrixDistinctValueBound A c) :
    (chanBoundedMinPlusMatLeft (c := c) ℓ tick bmm A B).eval oracle =
      Matrix.of fun i j => WithTop.some (intMinPlusMatMul hn A B i j) := by
  simp only [chanBoundedMinPlusMatLeft, FreeM.eval_map,
    eval_chanBoundedMinPlusMat hn hℓ oracle tick hbmm Bᵀ Aᵀ hA.transpose]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  have ht := congrFun (congrFun (intMinPlusMatMul_transpose hn A B) j) i
  simp only [Matrix.transpose_apply] at ht
  rw [ht]

/-- **Fact 5 complexity bound (`B` bounded, Chan 2010 Theorem 3.2)** (`\label{fac: 4}`,
`main.tex:401-409`): choosing `ℓ = ⌈n^((ω - 1)/2)⌉₊` for `2 ≤ ω ≤ 3`, if `n × n` Boolean matrix
multiplication costs `≤ c_bmm * n^ω`, then `chanBoundedMinPlusMat` runs in at most
`(2 * c_bmm + 11 * ct) * c * n^((3 + ω)/2)` operations. -/
theorem cost_chanBoundedMinPlusMat_le_rpow {Q : Type → Type} {n c : ℕ}
    (hn : 0 < n) (hc : 0 < c)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {c_bmm ct omega : ℝ}
    (hcbmm : 0 ≤ c_bmm) (hct : 0 ≤ ct) (homega1 : 2 ≤ omega) (homega2 : omega ≤ 3)
    (htick : tick.cost oracle weight ≤ ct)
    {bmm : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool)}
    (hbmm : ∀ X Y, (bmm X Y).cost oracle weight ≤ c_bmm * (n : ℝ) ^ omega)
    (A B : Matrix (Fin n) (Fin n) ℤ) :
    (chanBoundedMinPlusMat (c := c) ⌈(n : ℝ) ^ ((omega - 1) / 2)⌉₊ tick bmm A B).cost
        oracle weight ≤
      (2 * c_bmm + 11 * ct) * (c : ℝ) * (n : ℝ) ^ ((3 + omega) / 2) := by
  set μ := (omega - 1) / 2
  set ℓ := ⌈(n : ℝ) ^ μ⌉₊
  set g := blockCount n ℓ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hμ1 : (1 / 2 : ℝ) ≤ μ := by dsimp only [μ]; linarith
  have hμ2 : μ ≤ 1 := by dsimp only [μ]; linarith
  obtain ⟨hℓ_le, hg_le, hg_le_μ⟩ := blockCount_ceil_rpow_bounds hn hμ1 hμ2
  rw [chanBoundedMinPlusMat, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind]
  simp only [cost_tabulate, cost_tabulateMatrix]
  have hsort_row : ∀ i : Fin n,
      (liftUnitStep tick (List.mergeSortM (List.finRange n)
        (fun p q => do UnitStep.doTick; pure (decide (A i p ≤ A i q))))).cost oracle weight ≤
      (n : ℝ) * (Nat.clog 2 n : ℝ) * ct := fun i => by
    have hq := mergeSortM_countQueries_le UnitStep.honest (List.finRange n)
      (fun p q => do UnitStep.doTick; pure (decide (A i p ≤ A i q)))
      (fun _ _ => by simp [FreeM.countQueries_lift])
    simp only [List.length_finRange] at hq
    refine (cost_liftUnitStep_le oracle weight tick htick _).trans ?_
    have hqr : ((List.mergeSortM (List.finRange n)
        (fun p q => do UnitStep.doTick; pure (decide (A i p ≤ A i q)))).countQueries
          UnitStep.honest : ℝ) ≤ (n : ℝ) * (Nat.clog 2 n : ℝ) := by exact_mod_cast hq
    exact mul_le_mul_of_nonneg_right hqr hct
  have hsort_tot : ∑ i : Fin n, (liftUnitStep tick (List.mergeSortM (List.finRange n)
        (fun p q => do UnitStep.doTick; pure (decide (A i p ≤ A i q))))).cost oracle weight ≤
      2 * (c : ℝ) * (n : ℝ) ^ ((3 + omega) / 2) * ct := by
    have h1 : ∑ i : Fin n, (liftUnitStep tick (List.mergeSortM (List.finRange n)
        (fun p q => do UnitStep.doTick; pure (decide (A i p ≤ A i q))))).cost oracle weight ≤
        (n : ℝ) ^ 2 * (Nat.clog 2 n : ℝ) * ct := by
      calc _ ≤ ∑ _i : Fin n, ((n : ℝ) * (Nat.clog 2 n : ℝ) * ct) :=
            Finset.sum_le_sum fun i _ => hsort_row i
        _ = (n : ℝ) ^ 2 * (Nat.clog 2 n : ℝ) * ct := by simp [sq]; ring
    have hclog_le : (Nat.clog 2 n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hnat : (Nat.clog 2 n : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
        exact_mod_cast clog_two_le_two_sqrt n
      have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
        exact_mod_cast Nat.sqrt_le n
      linarith
    have hpow52 : (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) = (n : ℝ) ^ (5 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
      norm_num
    have h52_le : (n : ℝ) ^ (5 / 2 : ℝ) ≤ (n : ℝ) ^ ((3 + omega) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hbound : (n : ℝ) ^ 2 * (Nat.clog 2 n : ℝ) ≤
        2 * (c : ℝ) * (n : ℝ) ^ ((3 + omega) / 2) := by
      calc (n : ℝ) ^ 2 * (Nat.clog 2 n : ℝ)
          ≤ (n : ℝ) ^ 2 * (2 * Real.sqrt (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hclog_le (by positivity)
        _ = 2 * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by ring
        _ = 2 * (n : ℝ) ^ (5 / 2 : ℝ) := by rw [hpow52]
        _ ≤ 2 * (n : ℝ) ^ ((3 + omega) / 2) := by linarith
        _ ≤ 2 * (c : ℝ) * (n : ℝ) ^ ((3 + omega) / 2) := by
          nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ ((3 + omega) / 2) by positivity]
    exact h1.trans (mul_le_mul_of_nonneg_right hbound hct)
  have hU_tot : ∑ j : Fin n, (uniformDecompQ tick c (fun k => B k j)).cost oracle weight ≤
      2 * (c : ℝ) * (n : ℝ) ^ 2 * ct := by
    calc _ ≤ ∑ _j : Fin n, (2 * (c : ℝ) * (n : ℝ) * ct) :=
          Finset.sum_le_sum fun j _ => cost_uniformDecompQ_le oracle weight tick htick c _
      _ = 2 * (c : ℝ) * (n : ℝ) ^ 2 * ct := by simp [sq]; ring
  let sorted_v := (tabulate n fun i =>
    liftUnitStep tick
      (List.mergeSortM (List.finRange n)
        (fun p q => do UnitStep.doTick; pure (decide (A i p ≤ A i q))))).eval oracle
  let G_v : Fin n → Fin g → Finset (Fin n) := fun i => sortedGroupsOfList ℓ (sorted_v i)
  let Db_v := (tabulate n fun j => uniformDecompQ tick c (fun k => B k j)).eval oracle
  have hAbool : ∑ _b : Fin g, ∑ _i : Fin n, ∑ _k : Fin n,
      (do tick; pure (charVec (G_v _i _b) _k)).cost oracle weight ≤
        (g : ℝ) * (n : ℝ) ^ 2 * ct := by
    calc _ ≤ ∑ _b : Fin g, ∑ _i : Fin n, ∑ _k : Fin n, ct :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
            simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
      _ = (g : ℝ) * (n : ℝ) ^ 2 * ct := by simp [sq]; ring
  have hBbool : ∑ _r : Fin c, ∑ _k : Fin n, ∑ _j : Fin n,
      (do tick; pure (charVec (Db_v _j _r) _k)).cost oracle weight ≤
        (c : ℝ) * (n : ℝ) ^ 2 * ct := by
    calc _ ≤ ∑ _r : Fin c, ∑ _k : Fin n, ∑ _j : Fin n, ct :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
            simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
      _ = (c : ℝ) * (n : ℝ) ^ 2 * ct := by simp [sq]; ring
  let Ab := (tabulate g fun b =>
    tabulateMatrix n fun i k => do tick; pure (charVec (G_v i b) k)).eval oracle
  let Bb := (tabulate c fun r =>
    tabulateMatrix n fun k j => do tick; pure (charVec (Db_v j r) k)).eval oracle
  let fouter : Fin c → Matrix (Fin n) (Fin n) (WithTop ℤ) →
      FreeM Q (Matrix (Fin n) (Fin n) (WithTop ℤ)) :=
    fun r C₁ => do
      let D ← tabulate g fun b => bmm (Ab b) (Bb r)
      tabulateMatrix n fun i j => do
        let bi ← foldFinM g
          (fun b cur => do tick; pure (if cur.isNone && D b i j then some b else cur))
          none
        match bi with
        | none => pure (C₁ i j)
        | some b =>
          let best ← foldFinM ℓ
            (fun t cur => do
              tick
              match (sorted_v i)[b.1 * ℓ + t.1]? with
              | none => pure cur
              | some k =>
                if Bb r k j then
                  pure (match cur with
                    | none => some (A i k + B k j)
                    | some v => some (min v (A i k + B k j)))
                else pure cur)
            none
          pure (match best with | none => C₁ i j | some v => min (C₁ i j) (WithTop.some v))
  have hfold : (foldFinM c fouter (Matrix.of fun _ _ => ⊤)).cost oracle weight ≤
      (c : ℝ) * ((g : ℝ) * (c_bmm * (n : ℝ) ^ omega) +
        (n : ℝ) ^ 2 * (((g : ℝ) + (ℓ : ℝ)) * ct)) := by
    have hstep := cost_foldFinM_le oracle weight c fouter
      ((g : ℝ) * (c_bmm * (n : ℝ) ^ omega) + (n : ℝ) ^ 2 * (((g : ℝ) + (ℓ : ℝ)) * ct))
      (fun r C₁ => by
        dsimp only [fouter]
        rw [FreeM.cost_bind, cost_tabulate, cost_tabulateMatrix]
        have hd : ∑ b : Fin g, (bmm (Ab b) (Bb r)).cost oracle weight ≤
            (g : ℝ) * (c_bmm * (n : ℝ) ^ omega) := by
          calc _ ≤ ∑ _b : Fin g, (c_bmm * (n : ℝ) ^ omega) :=
                Finset.sum_le_sum fun _ _ => hbmm _ _
            _ = (g : ℝ) * (c_bmm * (n : ℝ) ^ omega) := by simp
        let D_v := (tabulate g fun b => bmm (Ab b) (Bb r)).eval oracle
        let ijbody (i j : Fin n) : FreeM Q (WithTop ℤ) := do
          let bi ← foldFinM g
            (fun b (cur : Option (Fin g)) => do
              tick
              pure (if cur.isNone && D_v b i j then some b else cur))
            none
          match bi with
          | none => pure (C₁ i j)
          | some b =>
            let best ← foldFinM ℓ
              (fun t (cur : Option ℤ) => do
                tick
                match (sorted_v i)[b.1 * ℓ + t.1]? with
                | none => pure cur
                | some k =>
                  if Bb r k j then
                    pure (match cur with
                      | none => some (A i k + B k j)
                      | some v => some (min v (A i k + B k j)))
                  else pure cur)
              none
            pure (match best with | none => C₁ i j | some v => min (C₁ i j) (WithTop.some v))
        have hij : ∑ i : Fin n, ∑ j : Fin n, (ijbody i j).cost oracle weight ≤
            (n : ℝ) ^ 2 * (((g : ℝ) + (ℓ : ℝ)) * ct) := by
          have hij1 : ∀ i j : Fin n,
              (ijbody i j).cost oracle weight ≤ ((g : ℝ) + (ℓ : ℝ)) * ct := fun i j => by
            dsimp only [ijbody]
            rw [FreeM.cost_bind]
            let fb : Fin g → Option (Fin g) → FreeM Q (Option (Fin g)) :=
              fun b cur => do tick; pure (if cur.isNone && D_v b i j then some b else cur)
            have hbi : (foldFinM g fb none).cost oracle weight ≤ (g : ℝ) * ct := by
              have := cost_foldFinM_le oracle weight g fb ct
                (fun _ _ => by simpa [fb, FreeM.cost_bind, FreeM.cost_pure] using htick) none
              simpa only [nsmul_eq_mul] using this
            let fscan (b : Fin g) : Fin ℓ → Option ℤ → FreeM Q (Option ℤ) :=
              fun t cur => do
                tick
                match (sorted_v i)[b.1 * ℓ + t.1]? with
                | none => pure cur
                | some k =>
                  if Bb r k j then
                    pure (match cur with
                      | none => some (A i k + B k j)
                      | some v => some (min v (A i k + B k j)))
                  else pure cur
            have hm : (match (foldFinM g fb none).eval oracle with
                | none => pure (C₁ i j)
                | some b => do
                  let best ← foldFinM ℓ (fscan b) none
                  pure (match best with
                    | none => C₁ i j
                    | some v => min (C₁ i j) (WithTop.some v))).cost oracle weight ≤
                (ℓ : ℝ) * ct := by
              cases (foldFinM g fb none).eval oracle with
              | none => simp only [FreeM.cost_pure]; positivity
              | some b =>
                rw [FreeM.cost_bind, FreeM.cost_pure, add_zero]
                have := cost_foldFinM_le oracle weight ℓ (fscan b) ct
                  (fun t cur => by
                    dsimp only [fscan]
                    rw [FreeM.cost_bind]
                    cases (sorted_v i)[b.1 * ℓ + t.1]? with
                    | none => simpa [FreeM.cost_pure] using htick
                    | some k =>
                      by_cases hb' : Bb r k j = true <;>
                        simpa [hb', FreeM.cost_pure] using htick) none
                simpa only [nsmul_eq_mul] using this
            linarith
          calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (((g : ℝ) + (ℓ : ℝ)) * ct) :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hij1 i j
            _ = (n : ℝ) ^ 2 * (((g : ℝ) + (ℓ : ℝ)) * ct) := by simp [sq]; ring
        linarith) (Matrix.of fun _ _ => ⊤)
    simpa only [nsmul_eq_mul] using hstep
  have hpow_bmm : (n : ℝ) ^ (1 - μ) * (n : ℝ) ^ omega = (n : ℝ) ^ ((3 + omega) / 2) := by
    rw [← Real.rpow_add hn_pos]; congr 1; dsimp only [μ]; ring
  have hpow_scan : (n : ℝ) ^ 2 * (n : ℝ) ^ μ = (n : ℝ) ^ ((3 + omega) / 2) := by
    rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; congr 1; dsimp only [μ]; push_cast
    ring
  have hbmm_term : (c : ℝ) * ((g : ℝ) * (c_bmm * (n : ℝ) ^ omega)) ≤
      2 * c_bmm * (c : ℝ) * (n : ℝ) ^ ((3 + omega) / 2) := by
    have h1 : (g : ℝ) * (c_bmm * (n : ℝ) ^ omega) ≤
        (2 * (n : ℝ) ^ (1 - μ)) * (c_bmm * (n : ℝ) ^ omega) :=
      mul_le_mul_of_nonneg_right hg_le (by positivity)
    have h2 : (2 * (n : ℝ) ^ (1 - μ)) * (c_bmm * (n : ℝ) ^ omega) =
        2 * c_bmm * (n : ℝ) ^ ((3 + omega) / 2) := by
      calc _ = 2 * c_bmm * ((n : ℝ) ^ (1 - μ) * (n : ℝ) ^ omega) := by ring
        _ = 2 * c_bmm * (n : ℝ) ^ ((3 + omega) / 2) := by rw [hpow_bmm]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans_eq h2) (Nat.cast_nonneg c)
    linarith
  have hn2_le : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((3 + omega) / 2) := by
    rw [← Real.rpow_natCast (n : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
  have hgn2_le : (g : ℝ) * (n : ℝ) ^ 2 ≤ 2 * (c : ℝ) * (n : ℝ) ^ ((3 + omega) / 2) := by
    calc (g : ℝ) * (n : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ μ) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hg_le_μ (by positivity)
      _ = 2 * ((n : ℝ) ^ 2 * (n : ℝ) ^ μ) := by ring
      _ = 2 * (n : ℝ) ^ ((3 + omega) / 2) := by rw [hpow_scan]
      _ ≤ 2 * (c : ℝ) * (n : ℝ) ^ ((3 + omega) / 2) := by
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ ((3 + omega) / 2) by positivity]
  have hscan_term : (c : ℝ) * ((n : ℝ) ^ 2 * ((g : ℝ) + (ℓ : ℝ))) ≤
      4 * (c : ℝ) * (n : ℝ) ^ ((3 + omega) / 2) := by
    have hgl : (g : ℝ) + (ℓ : ℝ) ≤ 4 * (n : ℝ) ^ μ := by linarith
    calc (c : ℝ) * ((n : ℝ) ^ 2 * ((g : ℝ) + (ℓ : ℝ)))
        ≤ (c : ℝ) * ((n : ℝ) ^ 2 * (4 * (n : ℝ) ^ μ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hgl (by positivity)) (Nat.cast_nonneg _)
      _ = 4 * (c : ℝ) * ((n : ℝ) ^ 2 * (n : ℝ) ^ μ) := by ring
      _ = 4 * (c : ℝ) * (n : ℝ) ^ ((3 + omega) / 2) := by rw [hpow_scan]
  have hcn2_le : (c : ℝ) * (n : ℝ) ^ 2 ≤ (c : ℝ) * (n : ℝ) ^ ((3 + omega) / 2) :=
    mul_le_mul_of_nonneg_left hn2_le (Nat.cast_nonneg _)
  have hticks_comb : 2 * (c : ℝ) * (n : ℝ) ^ 2 + (g : ℝ) * (n : ℝ) ^ 2 +
      (c : ℝ) * (n : ℝ) ^ 2 + (c : ℝ) * ((n : ℝ) ^ 2 * ((g : ℝ) + (ℓ : ℝ))) ≤
      9 * (c : ℝ) * (n : ℝ) ^ ((3 + omega) / 2) := by linarith
  have hticks_tot := mul_le_mul_of_nonneg_right hticks_comb hct
  linarith

/-- **Fact 5 complexity bound (`A` bounded, Chan 2010 Theorem 3.2)** (`\label{fac: 4}`,
`main.tex:401-409`). -/
theorem cost_chanBoundedMinPlusMatLeft_le_rpow {Q : Type → Type} {n c : ℕ}
    (hn : 0 < n) (hc : 0 < c)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {c_bmm ct omega : ℝ}
    (hcbmm : 0 ≤ c_bmm) (hct : 0 ≤ ct) (homega1 : 2 ≤ omega) (homega2 : omega ≤ 3)
    (htick : tick.cost oracle weight ≤ ct)
    {bmm : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool)}
    (hbmm : ∀ X Y, (bmm X Y).cost oracle weight ≤ c_bmm * (n : ℝ) ^ omega)
    (A B : Matrix (Fin n) (Fin n) ℤ) :
    (chanBoundedMinPlusMatLeft (c := c) ⌈(n : ℝ) ^ ((omega - 1) / 2)⌉₊ tick bmm A B).cost
        oracle weight ≤
      (2 * c_bmm + 11 * ct) * (c : ℝ) * (n : ℝ) ^ ((3 + omega) / 2) := by
  simpa only [chanBoundedMinPlusMatLeft, FreeM.cost_map] using
    cost_chanBoundedMinPlusMat_le_rpow hn hc oracle weight tick hcbmm hct homega1 homega2
      htick hbmm Bᵀ Aᵀ

/-- **Fact 5 concrete $O(c n^{2.688})$ specialization (`\label{fac: 4}`, `main.tex:401-409`)**:
at $\omega = 2.376$ (`(3 + 2.376) / 2 = 2.688`), `chanBoundedMinPlusMat` runs in at most
`(2 * c_bmm + 11 * ct) * c * n^2.688` operations. -/
theorem cost_chanBoundedMinPlusMat_2688 {Q : Type → Type} {n c : ℕ}
    (hn : 0 < n) (hc : 0 < c)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {c_bmm ct : ℝ}
    (hcbmm : 0 ≤ c_bmm) (hct : 0 ≤ ct)
    (htick : tick.cost oracle weight ≤ ct)
    {bmm : Matrix (Fin n) (Fin n) Bool → Matrix (Fin n) (Fin n) Bool →
      FreeM Q (Matrix (Fin n) (Fin n) Bool)}
    (hbmm : ∀ X Y, (bmm X Y).cost oracle weight ≤ c_bmm * (n : ℝ) ^ (2.376 : ℝ))
    (A B : Matrix (Fin n) (Fin n) ℤ) :
    (chanBoundedMinPlusMat (c := c) ⌈(n : ℝ) ^ (0.688 : ℝ)⌉₊ tick bmm A B).cost
        oracle weight ≤
      (2 * c_bmm + 11 * ct) * (c : ℝ) * (n : ℝ) ^ (2.688 : ℝ) := by
  have h := cost_chanBoundedMinPlusMat_le_rpow (c := c) hn hc oracle weight tick hcbmm hct
    (omega := (2.376 : ℝ)) (by norm_num) (by norm_num) htick hbmm A B
  have h1 : ((2.376 : ℝ) - 1) / 2 = (0.688 : ℝ) := by norm_num
  have h2 : (3 + (2.376 : ℝ)) / 2 = (2.688 : ℝ) := by norm_num
  rw [h1, h2] at h
  exact h

end Papers.arxiv_2309_01136
