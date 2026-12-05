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

public import Papers.arxiv_2309_01136.FFTConvolution
public import Papers.arxiv_2309_01136.MatrixProduct
public import CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: $(\min,+)$ Vector Convolution Algorithms and Hardness (`arXiv:2309.01136`)

This module formalizes Section 4 of Lingas and Persson (`arXiv:2309.01136`):

* **Algorithm 3 & Theorem 4** (`\label{fig: algo3}`, `main.tex:892-994`): $(\min,+)$ vector
  convolution for vectors `a` and `b` decomposed into `m_a` non-decreasing and `m_b`
  non-increasing subsequences (or vice versa), in $\tilde{O}(m_a m_b n^{3/2})$ total operations —
  both as a generic `FreeM` reduction to extreme-witness Boolean convolution AND as a 100%
  unconditional end-to-end FFT-backed instantiation (`algo3FFTMin`, `algo3FFTMax`,
  `theorem4_fft_nondecr_nonincr`, `theorem4_fft_nonincr_nondecr`).
* **Example 2** (`main.tex:997-1023`): concrete `6`-dimensional verification.
* **Fact 6** (`\label{fact: ale}`, `main.tex:1031-1059`; A. Cassis, proved in the paper):
  exact hardness reduction showing that $(\min,+)$ convolution of two non-decreasing (or two
  non-increasing) vectors is equally hard as general $(\min,+)$ convolution.
* **Algorithm 4 & Theorem 5** (`\label{fig: algo4}`, `main.tex:1060-1199`):
  $(\min,+)$ vector convolution when the entries of `a` or `b` range over at most `h` distinct
  integers, using `List.mergeSortM` ($O(n \log n)$ comparisons) and $\sqrt{n}$-size sorted groups,
  in $\tilde{O}(h n^{3/2})$ total operations — both as a generic reduction to Boolean convolution
  AND as a 100% unconditional end-to-end FFT-backed instantiation (`algo4FFT`, `algo4SymmFFT`,
  `theorem5_fft_b_bounded`, `theorem5_fft_a_bounded`).
-/

public section

namespace Papers.arxiv_2309_01136

open Cslib Cslib.FreeM Cslib.Query

/-! ### Helper: Updating a `WithTop ℤ` Convolution Vector and Lifting `UnitStep` -/

/-- Update coordinate `k` of `c` with `g k` when `g k = some val`. -/
def updateVecWithOption {m : ℕ} (g : Fin m → Option ℤ) (c : Fin m → WithTop ℤ) (k : Fin m) :
    WithTop ℤ :=
  match g k with
  | none => c k
  | some x => min (c k) (WithTop.some x)

/-- Run one coordinatewise update pass across `Fin m`, charging one `tick` per coordinate. -/
def updateVecPassQ {Q : Type → Type} {m : ℕ} (tick : FreeM Q Unit)
    (g : Fin m → Option ℤ) (c : Fin m → WithTop ℤ) : FreeM Q (Fin m → WithTop ℤ) :=
  tabulate m fun k => do
    tick
    pure (updateVecWithOption g c k)

private theorem eval_updateVecPassQ {Q : Type → Type} {m : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    (g : Fin m → Option ℤ) (c : Fin m → WithTop ℤ) :
    (updateVecPassQ tick g c).eval oracle = updateVecWithOption g c := by
  simp [updateVecPassQ, eval_tabulate]

private theorem cost_updateVecPassQ_le {Q : Type → Type} {m : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct : ℝ} (htick : tick.cost oracle weight ≤ ct)
    (g : Fin m → Option ℤ) (c : Fin m → WithTop ℤ) :
    (updateVecPassQ tick g c).cost oracle weight ≤ (m : ℝ) * ct := by
  simp only [updateVecPassQ, cost_tabulate]
  calc _ ≤ ∑ _k : Fin m, ct := Finset.sum_le_sum fun _ _ => by
        simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
    _ = (m : ℝ) * ct := by simp

private theorem foldFin2_vec_update_apply {L m_a m_b : ℕ}
    (G : Fin m_a → Fin m_b → Fin L → Option ℤ) (c₀ : Fin L → WithTop ℤ) (k : Fin L) :
    foldFin m_a (fun i c₁ => foldFin m_b (fun j c₂ => updateVecWithOption (G i j) c₂) c₁) c₀ k =
      foldFin m_a (fun i v₁ => foldFin m_b (fun j v₂ =>
        match G i j k with | none => v₂ | some x => min v₂ (WithTop.some x)) v₁) (c₀ k) := by
  have h1 : ∀ (m : ℕ) (H : Fin m → Fin L → Option ℤ) (c : Fin L → WithTop ℤ),
      foldFin m (fun j c₂ => updateVecWithOption (H j) c₂) c k =
      foldFin m (fun j v₂ =>
        match H j k with | none => v₂ | some x => min v₂ (WithTop.some x)) (c k) := by
    intro m
    induction m with
    | zero => intros; simp only [foldFin_zero]
    | succ m ih => intro H c; simp only [foldFin_succ]; rw [ih]; rfl
  induction m_a generalizing c₀ with
  | zero => simp only [foldFin_zero]
  | succ m_a ih =>
    simp only [foldFin_succ]
    rw [ih, h1]

/-- Lift a `FreeM UnitStep α` program into any `FreeM Q α` by interpreting `.tick` as `tick`. -/
def liftUnitStep {Q : Type → Type} {α : Type} (tick : FreeM Q Unit) (p : FreeM UnitStep α) :
    FreeM Q α :=
  p.liftM fun | UnitStep.tick => tick

/-- Evaluation of `liftUnitStep`. -/
theorem eval_liftUnitStep {Q : Type → Type} {α : Type}
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit) (p : FreeM UnitStep α) :
    (liftUnitStep tick p).eval oracle = p.eval UnitStep.honest := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    cases op
    change (tick >>= fun x => liftUnitStep tick (cont x)).eval oracle = _
    rw [FreeM.eval_bind, ih]
    rfl

/-- Cost bound for `liftUnitStep` in terms of `countQueries`. -/
theorem cost_liftUnitStep_le {Q : Type → Type} {α : Type}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct : ℝ} (htick : tick.cost oracle weight ≤ ct)
    (p : FreeM UnitStep α) :
    (liftUnitStep tick p).cost oracle weight ≤
      (p.countQueries UnitStep.honest : ℝ) * ct := by
  induction p with
  | pure a => simp [liftUnitStep]
  | lift_bind op cont ih =>
    cases op
    change (tick >>= fun x => liftUnitStep tick (cont x)).cost oracle weight ≤ _
    rw [FreeM.cost_bind]
    simp only [FreeM.bind_eq_bind, FreeM.countQueries_liftBind, Nat.cast_add, Nat.cast_one]
    have h1 : (liftUnitStep tick (cont (tick.eval oracle))).cost oracle weight ≤
        ((cont ()).countQueries UnitStep.honest : ℝ) * ct := ih ()
    linarith

/-! ### Algorithm 3 & Theorem 4 (`\label{fig: algo3}`, `main.tex:892-994`) -/

/-- **Algorithm 3** (`\label{fig: algo3}`, `main.tex:892-945`): computes the $(\min,+)$ vector
convolution of `a` and `b` from decompositions `Da` (size `m_a`) and `Db` (size `m_b`) by
forming Boolean vectors `char(a^i)`, `char(b^j)`, invoking the extreme-witness Boolean
convolution subroutine `extWit`, and updating coordinatewise minima. -/
def algo3 {Q : Type → Type} {n m_a m_b : ℕ} (tick : FreeM Q Unit)
    (extWit : (Fin n → Bool) → (Fin n → Bool) → FreeM Q (Fin (2 * n - 1) → Option (Fin n)))
    (a b : Fin n → ℤ) (Da : Fin m_a → Finset (Fin n)) (Db : Fin m_b → Finset (Fin n)) :
    FreeM Q (Fin (2 * n - 1) → WithTop ℤ) := do
  let a_bool ← tabulate m_a fun i => tabulate n fun l => do tick; pure (charVec (Da i) l)
  let b_bool ← tabulate m_b fun j => tabulate n fun l => do tick; pure (charVec (Db j) l)
  foldFinM m_a
    (fun i c₁ =>
      foldFinM m_b
        (fun j c₂ => do
          let w ← extWit (a_bool i) (b_bool j)
          updateVecPassQ tick
            (fun k =>
              match w k with
              | none => none
              | some l =>
                if hl : l ∈ convIndexSet n k then some (a l + b (convMate hl)) else none)
            c₂)
        c₁)
    (fun _ => ⊤)

/-- **Theorem 4 (non-decreasing `a`, non-increasing `b` correctness)** (`main.tex:947-994`). -/
theorem eval_algo3_nondecr_nonincr {Q : Type → Type} {n m_a m_b : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {extWit : (Fin n → Bool) → (Fin n → Bool) → FreeM Q (Fin (2 * n - 1) → Option (Fin n))}
    (hext : ∀ x y, IsMinConvWitnessVec x y ((extWit x y).eval oracle))
    (a b : Fin n → ℤ) {Da : Fin m_a → Finset (Fin n)} {Db : Fin m_b → Finset (Fin n)}
    (hDa : IsNonDecrDecomp a Da) (hDb : IsNonIncrDecomp b Db) :
    (algo3 tick extWit a b Da Db).eval oracle = fun k => WithTop.some (intMinPlusConv a b k) := by
  let w : Fin m_a → Fin m_b → Fin (2 * n - 1) → Option (Fin n) :=
    fun i j => (extWit (charVec (Da i)) (charVec (Db j))).eval oracle
  let G : Fin m_a → Fin m_b → Fin (2 * n - 1) → Option ℤ := fun i j k =>
    match w i j k with
    | none => none
    | some l => if hl : l ∈ convIndexSet n k then some (a l + b (convMate hl)) else none
  have heval : (algo3 tick extWit a b Da Db).eval oracle =
      foldFin m_a (fun i c₁ => foldFin m_b (fun j c₂ => updateVecWithOption (G i j) c₂) c₁)
        (fun _ => ⊤) := by
    simp only [algo3, FreeM.eval_bind, eval_tabulate, FreeM.eval_pure]
    exact eval_foldFinM oracle m_a _ _ (fun i c₁ =>
      eval_foldFinM oracle m_b _ _ (fun j c₂ => by
        simp [FreeM.eval_bind, eval_updateVecPassQ, G, w]) c₁) _
  funext k
  rw [heval, foldFin2_vec_update_apply]
  refine le_antisymm ?_ ?_
  · obtain ⟨l, hl, hlk⟩ := exists_eq_intMinPlusConv a b k
    obtain ⟨i, hli⟩ := hDa.1 l
    obtain ⟨j, hlj⟩ := hDb.1 (convMate hl)
    have hwit : IsConvWitness (charVec (Da i)) (charVec (Db j)) k l :=
      ⟨hl, by simp [hli], by simp [hlj]⟩
    obtain ⟨l₀, hl₀_eq, hl₀_min⟩ := (hext _ _).some_of_witness hwit
    obtain ⟨hl₀_mem, hle_sum⟩ :=
      remark4_nondecr_nonincr a b k (hDa.2 i) (hDb.2 j) hl₀_min l hl hli hlj
    have hg : G i j k = some (a l₀ + b (convMate hl₀_mem)) := by
      simp [G, w, hl₀_eq, hl₀_mem]
    exact (foldFin2_min_le_of_some (fun i j => G i j k) _ hg).trans
      (WithTop.coe_le_coe.mpr (hlk ▸ hle_sum))
  · refine le_foldFin2_min (fun i j => G i j k) ⊤ _ le_top fun i j x hx => ?_
    dsimp only [G] at hx
    cases hwij : w i j k with
    | none => simp [hwij] at hx
    | some l =>
      rw [hwij] at hx
      by_cases hl : l ∈ convIndexSet n k
      · simp only [hl, ↓reduceDIte, Option.some.injEq] at hx
        subst hx
        exact WithTop.coe_le_coe.mpr (intMinPlusConv_le a b k hl)
      · simp [hl] at hx

/-- **Theorem 4 (non-increasing `a`, non-decreasing `b` correctness)** (`main.tex:947-994`). -/
theorem eval_algo3_nonincr_nondecr {Q : Type → Type} {n m_a m_b : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {extWit : (Fin n → Bool) → (Fin n → Bool) → FreeM Q (Fin (2 * n - 1) → Option (Fin n))}
    (hext : ∀ x y, IsMaxConvWitnessVec x y ((extWit x y).eval oracle))
    (a b : Fin n → ℤ) {Da : Fin m_a → Finset (Fin n)} {Db : Fin m_b → Finset (Fin n)}
    (hDa : IsNonIncrDecomp a Da) (hDb : IsNonDecrDecomp b Db) :
    (algo3 tick extWit a b Da Db).eval oracle = fun k => WithTop.some (intMinPlusConv a b k) := by
  let w : Fin m_a → Fin m_b → Fin (2 * n - 1) → Option (Fin n) :=
    fun i j => (extWit (charVec (Da i)) (charVec (Db j))).eval oracle
  let G : Fin m_a → Fin m_b → Fin (2 * n - 1) → Option ℤ := fun i j k =>
    match w i j k with
    | none => none
    | some l => if hl : l ∈ convIndexSet n k then some (a l + b (convMate hl)) else none
  have heval : (algo3 tick extWit a b Da Db).eval oracle =
      foldFin m_a (fun i c₁ => foldFin m_b (fun j c₂ => updateVecWithOption (G i j) c₂) c₁)
        (fun _ => ⊤) := by
    simp only [algo3, FreeM.eval_bind, eval_tabulate, FreeM.eval_pure]
    exact eval_foldFinM oracle m_a _ _ (fun i c₁ =>
      eval_foldFinM oracle m_b _ _ (fun j c₂ => by
        simp [FreeM.eval_bind, eval_updateVecPassQ, G, w]) c₁) _
  funext k
  rw [heval, foldFin2_vec_update_apply]
  refine le_antisymm ?_ ?_
  · obtain ⟨l, hl, hlk⟩ := exists_eq_intMinPlusConv a b k
    obtain ⟨i, hli⟩ := hDa.1 l
    obtain ⟨j, hlj⟩ := hDb.1 (convMate hl)
    have hwit : IsConvWitness (charVec (Da i)) (charVec (Db j)) k l :=
      ⟨hl, by simp [hli], by simp [hlj]⟩
    obtain ⟨l₀, hl₀_eq, hl₀_max⟩ := (hext _ _).some_of_witness hwit
    obtain ⟨hl₀_mem, hle_sum⟩ :=
      remark4_nonincr_nondecr a b k (hDa.2 i) (hDb.2 j) hl₀_max l hl hli hlj
    have hg : G i j k = some (a l₀ + b (convMate hl₀_mem)) := by
      simp [G, w, hl₀_eq, hl₀_mem]
    exact (foldFin2_min_le_of_some (fun i j => G i j k) _ hg).trans
      (WithTop.coe_le_coe.mpr (hlk ▸ hle_sum))
  · refine le_foldFin2_min (fun i j => G i j k) ⊤ _ le_top fun i j x hx => ?_
    dsimp only [G] at hx
    cases hwij : w i j k with
    | none => simp [hwij] at hx
    | some l =>
      rw [hwij] at hx
      by_cases hl : l ∈ convIndexSet n k
      · simp only [hl, ↓reduceDIte, Option.some.injEq] at hx
        subst hx
        exact WithTop.coe_le_coe.mpr (intMinPlusConv_le a b k hl)
      · simp [hl] at hx

/-- **Theorem 4 (generic cost bound)** (`main.tex:985-993`): `m_a * m_b` extreme-witness Boolean
convolutions plus `(m_a + m_b) * n + m_a * m_b * (2 * n - 1)` elementary ticks. -/
theorem cost_algo3_le {Q : Type → Type} {n m_a m_b : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct τ : ℝ} (hct : 0 ≤ ct) (htick : tick.cost oracle weight ≤ ct)
    {extWit : (Fin n → Bool) → (Fin n → Bool) → FreeM Q (Fin (2 * n - 1) → Option (Fin n))}
    (hext : ∀ x y, (extWit x y).cost oracle weight ≤ τ)
    (a b : Fin n → ℤ) (Da : Fin m_a → Finset (Fin n)) (Db : Fin m_b → Finset (Fin n)) :
    (algo3 tick extWit a b Da Db).cost oracle weight ≤
      (m_a : ℝ) * (m_b : ℝ) * τ +
        ((m_a : ℝ) + (m_b : ℝ) + 2 * (m_a : ℝ) * (m_b : ℝ)) * (n : ℝ) * ct := by
  rw [algo3, FreeM.cost_bind, FreeM.cost_bind]
  simp only [cost_tabulate]
  have hA : ∑ _i : Fin m_a, ∑ _l : Fin n,
      (do tick; pure (charVec (Da _i) _l)).cost oracle weight ≤ (m_a : ℝ) * (n : ℝ) * ct := by
    calc _ ≤ ∑ _i : Fin m_a, ∑ _l : Fin n, ct :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
            simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
      _ = (m_a : ℝ) * (n : ℝ) * ct := by simp; ring
  have hB : ∑ _j : Fin m_b, ∑ _l : Fin n,
      (do tick; pure (charVec (Db _j) _l)).cost oracle weight ≤ (m_b : ℝ) * (n : ℝ) * ct := by
    calc _ ≤ ∑ _j : Fin m_b, ∑ _l : Fin n, ct :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
            simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
      _ = (m_b : ℝ) * (n : ℝ) * ct := by simp; ring
  have h2n : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
    exact_mod_cast this
  let ab := (tabulate m_a fun i => tabulate n fun l => do tick; pure (charVec (Da i) l)).eval oracle
  let bb := (tabulate m_b fun j => tabulate n fun l => do tick; pure (charVec (Db j) l)).eval oracle
  let finner (i : Fin m_a) : Fin m_b → (Fin (2 * n - 1) → WithTop ℤ) →
      FreeM Q (Fin (2 * n - 1) → WithTop ℤ) :=
    fun j c₂ => do
      let w ← extWit (ab i) (bb j)
      updateVecPassQ tick
        (fun k =>
          match w k with
          | none => none
          | some l =>
            if hl : l ∈ convIndexSet n k then some (a l + b (convMate hl)) else none)
        c₂
  let fouter : Fin m_a → (Fin (2 * n - 1) → WithTop ℤ) →
      FreeM Q (Fin (2 * n - 1) → WithTop ℤ) :=
    fun i c₁ => foldFinM m_b (finner i) c₁
  have hfold : (foldFinM m_a fouter (fun _ => ⊤)).cost oracle weight ≤
      (m_a : ℝ) * ((m_b : ℝ) * (τ + 2 * (n : ℝ) * ct)) := by
    have h := cost_foldFinM_le oracle weight m_a fouter
      ((m_b : ℝ) * (τ + 2 * (n : ℝ) * ct))
      (fun i c₁ => by
        have hinner := cost_foldFinM_le oracle weight m_b (finner i) (τ + 2 * (n : ℝ) * ct)
          (fun j c₂ => by
            dsimp only [finner]
            rw [FreeM.cost_bind]
            exact add_le_add (hext (ab i) (bb j))
              ((cost_updateVecPassQ_le oracle weight tick htick (m := 2 * n - 1) _ c₂).trans
                (mul_le_mul_of_nonneg_right h2n hct))) c₁
        simpa only [nsmul_eq_mul] using hinner) (fun _ => ⊤)
    simpa only [nsmul_eq_mul] using h
  linarith

/-- Unconditional FFT-backed Algorithm 3 (non-decreasing `a`, non-increasing `b`). -/
noncomputable def algo3FFTMin {n m_a m_b : ℕ} (a b : Fin n → ℤ)
    (Da : Fin m_a → Finset (Fin n)) (Db : Fin m_b → Finset (Fin n)) :
    FreeM (SumQuery UnitStep (ArithQuery ℂ)) (Fin (2 * n - 1) → WithTop ℤ) :=
  algo3 (SumQuery.liftInl .tick) minWitnessConvFFT a b Da Db

/-- Unconditional FFT-backed Algorithm 3 (non-increasing `a`, non-decreasing `b`). -/
noncomputable def algo3FFTMax {n m_a m_b : ℕ} (a b : Fin n → ℤ)
    (Da : Fin m_a → Finset (Fin n)) (Db : Fin m_b → Finset (Fin n)) :
    FreeM (SumQuery UnitStep (ArithQuery ℂ)) (Fin (2 * n - 1) → WithTop ℤ) :=
  algo3 (SumQuery.liftInl .tick) maxWitnessConvFFT a b Da Db

/-- **Theorem 4 (unconditional end-to-end FFT instantiation, non-decreasing / non-increasing)**
(`main.tex:947-994`): `algo3FFTMin` computes the exact $(\min,+)$ convolution in
`68 * m_a * m_b * n^(3/2) * (log₂ n + 2)` total unit steps and complex arithmetic operations,
i.e., $\tilde{O}(m_a m_b n^{1.5})$ time, strictly under standard Lean axioms. -/
theorem theorem4_fft_nondecr_nonincr {n m_a m_b : ℕ}
    (hn : 0 < n) (hma : 0 < m_a) (hmb : 0 < m_b)
    (a b : Fin n → ℤ) {Da : Fin m_a → Finset (Fin n)} {Db : Fin m_b → Finset (Fin n)}
    (hDa : IsNonDecrDecomp a Da) (hDb : IsNonIncrDecomp b Db) :
    (algo3FFTMin a b Da Db).eval honestUnitArith =
      (fun k => WithTop.some (intMinPlusConv a b k)) ∧
    (algo3FFTMin a b Da Db).cost honestUnitArith (fun _ => (1 : ℝ)) ≤
      68 * (m_a : ℝ) * (m_b : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
  refine ⟨eval_algo3_nondecr_nonincr honestUnitArith _ eval_minWitnessConvFFT a b hDa hDb, ?_⟩
  rw [algo3FFTMin]
  have h := cost_algo3_le honestUnitArith (fun _ => (1 : ℝ)) (SumQuery.liftInl .tick)
    zero_le_one (by simp [FreeM.cost_lift])
    (fun x y => cost_minWitnessConvFFT_le hn x y) a b Da Db
  have hma1 : (1 : ℝ) ≤ (m_a : ℝ) := by exact_mod_cast hma
  have hmb1 : (1 : ℝ) ≤ (m_b : ℝ) := by exact_mod_cast hmb
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum : (m_a : ℝ) + (m_b : ℝ) + 2 * (m_a : ℝ) * (m_b : ℝ) ≤
      4 * (m_a : ℝ) * (m_b : ℝ) := by nlinarith
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hlog : (1 : ℝ) ≤ (Nat.log 2 n + 2 : ℝ) := by
      have : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
      linarith
    calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) :=
          mul_le_mul hpow hlog zero_le_one (by positivity)
  have hmul : ((m_a : ℝ) + (m_b : ℝ) + 2 * (m_a : ℝ) * (m_b : ℝ)) * (n : ℝ) * 1 ≤
      4 * (m_a : ℝ) * (m_b : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
    have h1 := mul_le_mul hsum hn_le (by positivity) (by positivity)
    linarith
  have h64 : (m_a : ℝ) * (m_b : ℝ) * (64 * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ)) =
      64 * (m_a : ℝ) * (m_b : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by ring
  linarith

/-- **Theorem 4 (unconditional end-to-end FFT instantiation, non-increasing / non-decreasing)**
(`main.tex:947-994`). -/
theorem theorem4_fft_nonincr_nondecr {n m_a m_b : ℕ}
    (hn : 0 < n) (hma : 0 < m_a) (hmb : 0 < m_b)
    (a b : Fin n → ℤ) {Da : Fin m_a → Finset (Fin n)} {Db : Fin m_b → Finset (Fin n)}
    (hDa : IsNonIncrDecomp a Da) (hDb : IsNonDecrDecomp b Db) :
    (algo3FFTMax a b Da Db).eval honestUnitArith =
      (fun k => WithTop.some (intMinPlusConv a b k)) ∧
    (algo3FFTMax a b Da Db).cost honestUnitArith (fun _ => (1 : ℝ)) ≤
      68 * (m_a : ℝ) * (m_b : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
  refine ⟨eval_algo3_nonincr_nondecr honestUnitArith _ eval_maxWitnessConvFFT a b hDa hDb, ?_⟩
  rw [algo3FFTMax]
  have h := cost_algo3_le honestUnitArith (fun _ => (1 : ℝ)) (SumQuery.liftInl .tick)
    zero_le_one (by simp [FreeM.cost_lift])
    (fun x y => cost_maxWitnessConvFFT_le hn x y) a b Da Db
  have hma1 : (1 : ℝ) ≤ (m_a : ℝ) := by exact_mod_cast hma
  have hmb1 : (1 : ℝ) ≤ (m_b : ℝ) := by exact_mod_cast hmb
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsum : (m_a : ℝ) + (m_b : ℝ) + 2 * (m_a : ℝ) * (m_b : ℝ) ≤
      4 * (m_a : ℝ) * (m_b : ℝ) := by nlinarith
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
    have hpow : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    have hlog : (1 : ℝ) ≤ (Nat.log 2 n + 2 : ℝ) := by
      have : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
      linarith
    calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) :=
          mul_le_mul hpow hlog zero_le_one (by positivity)
  have hmul : ((m_a : ℝ) + (m_b : ℝ) + 2 * (m_a : ℝ) * (m_b : ℝ)) * (n : ℝ) * 1 ≤
      4 * (m_a : ℝ) * (m_b : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
    have h1 := mul_le_mul hsum hn_le (by positivity) (by positivity)
    linarith
  have h64 : (m_a : ℝ) * (m_b : ℝ) * (64 * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ)) =
      64 * (m_a : ℝ) * (m_b : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by ring
  linarith

/-! ### Example 2 (`main.tex:997-1023`) -/

/-- Vector `a = (1, 7, 3, 9, 8, 4)` from Example 2 (`main.tex:1000`). -/
def example2VecA : Fin 6 → ℤ := ![1, 7, 3, 9, 8, 4]

/-- Vector `b = (13, 7, 11, 5, 10, 2)` from Example 2 (`main.tex:1010`). -/
def example2VecB : Fin 6 → ℤ := ![13, 7, 11, 5, 10, 2]

/-- Three non-decreasing subsequences of `example2VecA` (`main.tex:1004`). -/
def example2VecADecomp : Fin 3 → Finset (Fin 6)
  | ⟨0, _⟩ => {0, 1, 3}
  | ⟨1, _⟩ => {2, 4}
  | ⟨2, _⟩ => {5}

/-- Two non-increasing subsequences of `example2VecB` (`main.tex:1010`). -/
def example2VecBDecomp : Fin 2 → Finset (Fin 6)
  | ⟨0, _⟩ => {0, 2, 4}
  | ⟨1, _⟩ => {1, 3, 5}

/-- Verification of Example 2 (`main.tex:997-1023`): the decompositions are non-decreasing and
non-increasing respectively, and `c_4 = 11`. -/
theorem example2_verified :
    IsNonDecrDecomp example2VecA example2VecADecomp ∧
    IsNonIncrDecomp example2VecB example2VecBDecomp ∧
    intMinPlusConv example2VecA example2VecB ⟨4, by decide⟩ = 11 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro k; fin_cases k
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  · intro i a ha b hb hab
    fin_cases i <;> simp only [example2VecADecomp, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at ha hb
    · rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | exact le_rfl | decide | (exfalso; revert hab; decide)
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact le_rfl | decide | (exfalso; revert hab; decide)
    · subst ha; subst hb; exact le_rfl
  · intro k; fin_cases k
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
  · intro j a ha b hb hab
    fin_cases j <;> simp only [example2VecBDecomp, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at ha hb <;>
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | exact le_rfl | decide | (exfalso; revert hab; decide)
  · let k0 : Fin (2 * 6 - 1) := ⟨4, by decide⟩
    refine le_antisymm ?_ ?_
    · have h0 : (0 : Fin 6) ∈ convIndexSet 6 k0 := by rw [mem_convIndexSet_iff]; decide
      have hm0 : convMate h0 = (4 : Fin 6) := by apply Fin.ext; rw [val_convMate]; decide
      refine (intMinPlusConv_le (n := 6) example2VecA example2VecB k0 h0).trans ?_
      rw [hm0]; decide
    · rw [le_intMinPlusConv_iff]
      intro l hl
      have hmem : l.1 ≤ 4 ∧ 4 - l.1 < 6 := mem_convIndexSet_iff.mp hl
      have hm : convMate hl = ⟨4 - l.1, hmem.2⟩ := by apply Fin.ext; exact val_convMate hl
      rw [hm]
      clear hl hm
      fin_cases l <;> (revert hmem; decide)

/-- Companion witness for Example 2 (`main.tex:1000` vs. `main.tex:1010`, `arXiv:2309.01136`):
with the literal entry `b_5 = 12` printed at `main.tex:1000`, `example2VecBDecomp 1 = {1, 3, 5}`
is not non-increasing (`5 < 12`), whereas `c_4 = 11` holds for both `b_5 = 12` and `b_5 = 2`. -/
theorem example2_literal_b5_not_antitone :
    ¬AntitoneOn (![13, 7, 11, 5, 10, 12] : Fin 6 → ℤ) (example2VecBDecomp 1) ∧
    intMinPlusConv example2VecA (![13, 7, 11, 5, 10, 12] : Fin 6 → ℤ) ⟨4, by decide⟩ = 11 := by
  refine ⟨fun h => ?_, ?_⟩
  · have hle := h (show (3 : Fin 6) ∈ (example2VecBDecomp 1 : Set (Fin 6)) by decide)
      (show (5 : Fin 6) ∈ (example2VecBDecomp 1 : Set (Fin 6)) by decide)
      (by decide : (3 : Fin 6) ≤ 5)
    revert hle; decide
  · let k0 : Fin (2 * 6 - 1) := ⟨4, by decide⟩
    refine le_antisymm ?_ ?_
    · have h0 : (0 : Fin 6) ∈ convIndexSet 6 k0 := by rw [mem_convIndexSet_iff]; decide
      have hm0 : convMate h0 = (4 : Fin 6) := by apply Fin.ext; rw [val_convMate]; decide
      refine (intMinPlusConv_le (n := 6) example2VecA _ k0 h0).trans ?_
      rw [hm0]; decide
    · rw [le_intMinPlusConv_iff]
      intro l hl
      have hmem : l.1 ≤ 4 ∧ 4 - l.1 < 6 := mem_convIndexSet_iff.mp hl
      have hm : convMate hl = ⟨4 - l.1, hmem.2⟩ := by apply Fin.ext; exact val_convMate hl
      rw [hm]
      clear hl hm
      fin_cases l <;> (revert hmem; decide)

/-! ### Fact 6 (`\label{fact: ale}`,
  `main.tex:1031-1059`): Hardness of Same-Monotonicity Convolution -/

/-- Maximum absolute value `M` of a coordinate in two `n`-dimensional integer vectors `a`, `b`. -/
def vecMaxAbs {n : ℕ} (a b : Fin n → ℤ) : ℤ :=
  ((Finset.univ.sup fun i : Fin n => max (a i).natAbs (b i).natAbs : ℕ) : ℤ)

theorem abs_le_vecMaxAbs {n : ℕ} (a b : Fin n → ℤ) (i : Fin n) :
    |a i| ≤ vecMaxAbs a b ∧ |b i| ≤ vecMaxAbs a b := by
  have h := Finset.le_sup (f := fun i : Fin n => max (a i).natAbs (b i).natAbs) (Finset.mem_univ i)
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact ⟨Nat.cast_le.mpr ((le_max_left _ _).trans h),
    Nat.cast_le.mpr ((le_max_right _ _).trans h)⟩

/-- Shift `v'_i = v_i + 2 * i * M` (making `v'` non-decreasing). -/
def vecShiftPos {n : ℕ} (M : ℤ) (v : Fin n → ℤ) : Fin n → ℤ :=
  fun i => v i + 2 * (i.1 : ℤ) * M

/-- Shift `v''_i = v_i - 2 * i * M` (making `v''` non-increasing). -/
def vecShiftNeg {n : ℕ} (M : ℤ) (v : Fin n → ℤ) : Fin n → ℤ :=
  fun i => v i - 2 * (i.1 : ℤ) * M

theorem monotone_vecShiftPos {n : ℕ} {M : ℤ} {v : Fin n → ℤ} (hM : ∀ i, |v i| ≤ M) :
    Monotone (vecShiftPos M v) := by
  intro i j hle
  simp only [vecShiftPos]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have h1 := (abs_le.mp (hM i)).2
    have h2 := (abs_le.mp (hM j)).1
    have hM0 : 0 ≤ M := (abs_nonneg (v i)).trans (hM i)
    have hij : (i.1 : ℤ) + 1 ≤ (j.1 : ℤ) := by exact_mod_cast hlt
    nlinarith

theorem antitone_vecShiftNeg {n : ℕ} {M : ℤ} {v : Fin n → ℤ} (hM : ∀ i, |v i| ≤ M) :
    Antitone (vecShiftNeg M v) := by
  intro i j hle
  simp only [vecShiftNeg]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · have h1 := (abs_le.mp (hM i)).1
    have h2 := (abs_le.mp (hM j)).2
    have hM0 : 0 ≤ M := (abs_nonneg (v i)).trans (hM i)
    have hij : (i.1 : ℤ) + 1 ≤ (j.1 : ℤ) := by exact_mod_cast hlt
    nlinarith

/-- **Fact 6 identity (both non-decreasing)** (`\label{fact: ale}`, `main.tex:1051-1053`):
`c'_k = c_k + 2 * k * M`. -/
theorem intMinPlusConv_vecShiftPos {n : ℕ} (M : ℤ) (a b : Fin n → ℤ) (k : Fin (2 * n - 1)) :
    intMinPlusConv (vecShiftPos M a) (vecShiftPos M b) k =
      intMinPlusConv a b k + 2 * (k.1 : ℤ) * M := by
  refine le_antisymm ?_ ?_
  · obtain ⟨l, hl, hlk⟩ := exists_eq_intMinPlusConv a b k
    have hle := intMinPlusConv_le (vecShiftPos M a) (vecShiftPos M b) k hl
    have hsum : vecShiftPos M a l + vecShiftPos M b (convMate hl) =
        a l + b (convMate hl) + 2 * (k.1 : ℤ) * M := by
      have hsub : (l.1 : ℤ) + ((convMate hl).1 : ℤ) = (k.1 : ℤ) := by
        exact_mod_cast val_add_val_convMate hl
      simp only [vecShiftPos]
      rw [← hsub]; ring
    linarith
  · rw [le_intMinPlusConv_iff]
    intro l hl
    have hle := intMinPlusConv_le a b k hl
    have hsum : vecShiftPos M a l + vecShiftPos M b (convMate hl) =
        a l + b (convMate hl) + 2 * (k.1 : ℤ) * M := by
      have hsub : (l.1 : ℤ) + ((convMate hl).1 : ℤ) = (k.1 : ℤ) := by
        exact_mod_cast val_add_val_convMate hl
      simp only [vecShiftPos]
      rw [← hsub]; ring
    linarith

/-- **Fact 6 identity (both non-increasing)** (`\label{fact: ale}`, `main.tex:1054-1058`):
`c''_k = c_k - 2 * k * M`. -/
theorem intMinPlusConv_vecShiftNeg {n : ℕ} (M : ℤ) (a b : Fin n → ℤ) (k : Fin (2 * n - 1)) :
    intMinPlusConv (vecShiftNeg M a) (vecShiftNeg M b) k =
      intMinPlusConv a b k - 2 * (k.1 : ℤ) * M := by
  refine le_antisymm ?_ ?_
  · obtain ⟨l, hl, hlk⟩ := exists_eq_intMinPlusConv a b k
    have hle := intMinPlusConv_le (vecShiftNeg M a) (vecShiftNeg M b) k hl
    have hsum : vecShiftNeg M a l + vecShiftNeg M b (convMate hl) =
        a l + b (convMate hl) - 2 * (k.1 : ℤ) * M := by
      have hsub : (l.1 : ℤ) + ((convMate hl).1 : ℤ) = (k.1 : ℤ) := by
        exact_mod_cast val_add_val_convMate hl
      simp only [vecShiftNeg]
      rw [← hsub]; ring
    linarith
  · rw [le_intMinPlusConv_iff]
    intro l hl
    have hle := intMinPlusConv_le a b k hl
    have hsum : vecShiftNeg M a l + vecShiftNeg M b (convMate hl) =
        a l + b (convMate hl) - 2 * (k.1 : ℤ) * M := by
      have hsub : (l.1 : ℤ) + ((convMate hl).1 : ℤ) = (k.1 : ℤ) := by
        exact_mod_cast val_add_val_convMate hl
      simp only [vecShiftNeg]
      rw [← hsub]; ring
    linarith

private theorem foldFin_max_vecMaxAbs {n : ℕ} (a b : Fin n → ℤ) :
    foldFin n (fun i cur => max cur (max |a i| |b i|)) (0 : ℤ) = vecMaxAbs a b := by
  have heq : ∀ i, max |a i| |b i| = ((max (a i).natAbs (b i).natAbs : ℕ) : ℤ) :=
    fun i => by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Nat.cast_max]
  simp only [heq, foldFin_max_int_nat _ le_rfl, vecMaxAbs]
  exact max_eq_right (Nat.cast_nonneg _)

/-- **Fact 6 `FreeM` reduction (both non-decreasing)** (`\label{fact: ale}`, `main.tex:1031-1059`):
reduces arbitrary `n`-dimensional $(\min,+)$ vector convolution to 1 call to a solver for
non-decreasing vectors plus `5 * n` elementary ticks. -/
def minPlusConvViaMonotone {Q : Type → Type} {n : ℕ} (tick : FreeM Q Unit)
    (solver : (Fin n → ℤ) → (Fin n → ℤ) → FreeM Q (Fin (2 * n - 1) → ℤ))
    (a b : Fin n → ℤ) : FreeM Q (Fin (2 * n - 1) → ℤ) := do
  let M ← foldFinM n (fun i cur => do tick; pure (max cur (max |a i| |b i|))) (0 : ℤ)
  let a' ← tabulate n fun i => do tick; pure (a i + 2 * (i.1 : ℤ) * M)
  let b' ← tabulate n fun i => do tick; pure (b i + 2 * (i.1 : ℤ) * M)
  let c' ← solver a' b'
  tabulate (2 * n - 1) fun k => do tick; pure (c' k - 2 * (k.1 : ℤ) * M)

/-- **Fact 6 `FreeM` reduction (both non-increasing)** (`\label{fact: ale}`,
`main.tex:1054-1058`). -/
def minPlusConvViaAntitone {Q : Type → Type} {n : ℕ} (tick : FreeM Q Unit)
    (solver : (Fin n → ℤ) → (Fin n → ℤ) → FreeM Q (Fin (2 * n - 1) → ℤ))
    (a b : Fin n → ℤ) : FreeM Q (Fin (2 * n - 1) → ℤ) := do
  let M ← foldFinM n (fun i cur => do tick; pure (max cur (max |a i| |b i|))) (0 : ℤ)
  let a' ← tabulate n fun i => do tick; pure (a i - 2 * (i.1 : ℤ) * M)
  let b' ← tabulate n fun i => do tick; pure (b i - 2 * (i.1 : ℤ) * M)
  let c' ← solver a' b'
  tabulate (2 * n - 1) fun k => do tick; pure (c' k + 2 * (k.1 : ℤ) * M)

/-- **Fact 6 correctness & cost (both non-decreasing)**: any `τ`-cost solver for non-decreasing
$(\min,+)$ convolution solves general $(\min,+)$ convolution in `τ + 5 * n * ct` operations. -/
theorem eval_and_cost_minPlusConvViaMonotone {Q : Type → Type} {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct τ : ℝ} (hct : 0 ≤ ct) (htick : tick.cost oracle weight ≤ ct)
    {solver : (Fin n → ℤ) → (Fin n → ℤ) → FreeM Q (Fin (2 * n - 1) → ℤ)}
    (hsolver : ∀ a' b', Monotone a' → Monotone b' →
      (solver a' b').eval oracle = intMinPlusConv a' b')
    (hcost : ∀ a' b', (solver a' b').cost oracle weight ≤ τ)
    (a b : Fin n → ℤ) :
    (minPlusConvViaMonotone tick solver a b).eval oracle = intMinPlusConv a b ∧
    (minPlusConvViaMonotone tick solver a b).cost oracle weight ≤ τ + 5 * (n : ℝ) * ct := by
  have hM_eq : (foldFinM n (fun i cur => do tick; pure (max cur (max |a i| |b i|)))
      (0 : ℤ)).eval oracle = vecMaxAbs a b := by
    rw [eval_foldFinM oracle n _ _
      (fun _ _ => by simp only [FreeM.eval_bind, FreeM.eval_pure]; rfl) (0 : ℤ)]
    exact foldFin_max_vecMaxAbs a b
  constructor
  · simp only [minPlusConvViaMonotone, FreeM.eval_bind, eval_tabulate, FreeM.eval_pure, hM_eq]
    change (fun k => (solver (vecShiftPos (vecMaxAbs a b) a)
      (vecShiftPos (vecMaxAbs a b) b)).eval oracle k - 2 * (k.1 : ℤ) * vecMaxAbs a b) =
      intMinPlusConv a b
    rw [hsolver _ _ (monotone_vecShiftPos fun i => (abs_le_vecMaxAbs a b i).1)
      (monotone_vecShiftPos fun i => (abs_le_vecMaxAbs a b i).2)]
    funext k
    rw [intMinPlusConv_vecShiftPos]
    ring
  · rw [minPlusConvViaMonotone, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind]
    simp only [cost_tabulate]
    let fM : Fin n → ℤ → FreeM Q ℤ := fun i cur => do tick; pure (max cur (max |a i| |b i|))
    let Mprog := foldFinM n fM (0 : ℤ)
    let Mval := Mprog.eval oracle
    have hMcost : Mprog.cost oracle weight ≤ (n : ℝ) * ct := by
      have h := cost_foldFinM_le oracle weight n fM ct
        (fun _ _ => by dsimp only [fM]; simpa [FreeM.cost_bind, FreeM.cost_pure] using htick)
        (0 : ℤ)
      simpa only [nsmul_eq_mul] using h
    have hAcost : ∑ _i : Fin n,
        (do tick; pure (a _i + 2 * (_i.1 : ℤ) * Mval)).cost oracle weight ≤ (n : ℝ) * ct := by
      calc _ ≤ ∑ _i : Fin n, ct := Finset.sum_le_sum fun _ _ => by
            simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
        _ = (n : ℝ) * ct := by simp
    have hBcost : ∑ _i : Fin n,
        (do tick; pure (b _i + 2 * (_i.1 : ℤ) * Mval)).cost oracle weight ≤ (n : ℝ) * ct := by
      calc _ ≤ ∑ _i : Fin n, ct := Finset.sum_le_sum fun _ _ => by
            simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
        _ = (n : ℝ) * ct := by simp
    let a_v := (tabulate n fun i => do tick; pure (a i + 2 * (i.1 : ℤ) * Mval)).eval oracle
    let b_v := (tabulate n fun i => do tick; pure (b i + 2 * (i.1 : ℤ) * Mval)).eval oracle
    let c_v := (solver a_v b_v).eval oracle
    have hCcost : ∑ _k : Fin (2 * n - 1),
        (do tick; pure (c_v _k - 2 * (_k.1 : ℤ) * Mval)).cost oracle weight ≤
        2 * (n : ℝ) * ct := by
      have h2n : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
        exact_mod_cast this
      calc _ ≤ ∑ _k : Fin (2 * n - 1), ct := Finset.sum_le_sum fun _ _ => by
            simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
        _ = ((2 * n - 1 : ℕ) : ℝ) * ct := by simp
        _ ≤ 2 * (n : ℝ) * ct := mul_le_mul_of_nonneg_right h2n hct
    have hscost := hcost a_v b_v
    linarith

/-- **Fact 6 correctness & cost (both non-increasing)**: any `τ`-cost solver for non-increasing
$(\min,+)$ convolution solves general $(\min,+)$ convolution in `τ + 5 * n * ct` operations. -/
theorem eval_and_cost_minPlusConvViaAntitone {Q : Type → Type} {n : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct τ : ℝ} (hct : 0 ≤ ct) (htick : tick.cost oracle weight ≤ ct)
    {solver : (Fin n → ℤ) → (Fin n → ℤ) → FreeM Q (Fin (2 * n - 1) → ℤ)}
    (hsolver : ∀ a' b', Antitone a' → Antitone b' →
      (solver a' b').eval oracle = intMinPlusConv a' b')
    (hcost : ∀ a' b', (solver a' b').cost oracle weight ≤ τ)
    (a b : Fin n → ℤ) :
    (minPlusConvViaAntitone tick solver a b).eval oracle = intMinPlusConv a b ∧
    (minPlusConvViaAntitone tick solver a b).cost oracle weight ≤ τ + 5 * (n : ℝ) * ct := by
  have hM_eq : (foldFinM n (fun i cur => do tick; pure (max cur (max |a i| |b i|)))
      (0 : ℤ)).eval oracle = vecMaxAbs a b := by
    rw [eval_foldFinM oracle n _ _
      (fun _ _ => by simp only [FreeM.eval_bind, FreeM.eval_pure]; rfl) (0 : ℤ)]
    exact foldFin_max_vecMaxAbs a b
  constructor
  · simp only [minPlusConvViaAntitone, FreeM.eval_bind, eval_tabulate, FreeM.eval_pure, hM_eq]
    change (fun k => (solver (vecShiftNeg (vecMaxAbs a b) a)
      (vecShiftNeg (vecMaxAbs a b) b)).eval oracle k + 2 * (k.1 : ℤ) * vecMaxAbs a b) =
      intMinPlusConv a b
    rw [hsolver _ _ (antitone_vecShiftNeg fun i => (abs_le_vecMaxAbs a b i).1)
      (antitone_vecShiftNeg fun i => (abs_le_vecMaxAbs a b i).2)]
    funext k
    rw [intMinPlusConv_vecShiftNeg]
    ring
  · rw [minPlusConvViaAntitone, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind]
    simp only [cost_tabulate]
    let fM : Fin n → ℤ → FreeM Q ℤ := fun i cur => do tick; pure (max cur (max |a i| |b i|))
    let Mprog := foldFinM n fM (0 : ℤ)
    let Mval := Mprog.eval oracle
    have hMcost : Mprog.cost oracle weight ≤ (n : ℝ) * ct := by
      have h := cost_foldFinM_le oracle weight n fM ct
        (fun _ _ => by dsimp only [fM]; simpa [FreeM.cost_bind, FreeM.cost_pure] using htick)
        (0 : ℤ)
      simpa only [nsmul_eq_mul] using h
    have hAcost : ∑ _i : Fin n,
        (do tick; pure (a _i - 2 * (_i.1 : ℤ) * Mval)).cost oracle weight ≤ (n : ℝ) * ct := by
      calc _ ≤ ∑ _i : Fin n, ct := Finset.sum_le_sum fun _ _ => by
            simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
        _ = (n : ℝ) * ct := by simp
    have hBcost : ∑ _i : Fin n,
        (do tick; pure (b _i - 2 * (_i.1 : ℤ) * Mval)).cost oracle weight ≤ (n : ℝ) * ct := by
      calc _ ≤ ∑ _i : Fin n, ct := Finset.sum_le_sum fun _ _ => by
            simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
        _ = (n : ℝ) * ct := by simp
    let a_v := (tabulate n fun i => do tick; pure (a i - 2 * (i.1 : ℤ) * Mval)).eval oracle
    let b_v := (tabulate n fun i => do tick; pure (b i - 2 * (i.1 : ℤ) * Mval)).eval oracle
    let c_v := (solver a_v b_v).eval oracle
    have hCcost : ∑ _k : Fin (2 * n - 1),
        (do tick; pure (c_v _k + 2 * (_k.1 : ℤ) * Mval)).cost oracle weight ≤
        2 * (n : ℝ) * ct := by
      have h2n : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        have : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
        exact_mod_cast this
      calc _ ≤ ∑ _k : Fin (2 * n - 1), ct := Finset.sum_le_sum fun _ _ => by
            simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
        _ = ((2 * n - 1 : ℕ) : ℝ) * ct := by simp
        _ ≤ 2 * (n : ℝ) * ct := mul_le_mul_of_nonneg_right h2n hct
    have hscost := hcost a_v b_v
    linarith

/-! ### Algorithm 4 & Theorem 5 -/

/-- Partition the sorted index list `sorted : List (Fin n)` of length `n` into `g = blockCount n ℓ`
groups of size at most `ℓ`. -/
def sortedGroupsOfList {n : ℕ} (ℓ : ℕ) (sorted : List (Fin n)) :
    Fin (blockCount n ℓ) → Finset (Fin n) :=
  fun i => ((sorted.drop (i.1 * ℓ)).take ℓ).toFinset

/-- Any entry at offset `i.1 * ℓ + t.1` (`t : Fin ℓ`) of `sorted` belongs to
`sortedGroupsOfList ℓ sorted i`. -/
theorem mem_sortedGroupsOfList_of_getElem? {n ℓ : ℕ} {sorted : List (Fin n)}
    {i : Fin (blockCount n ℓ)} {t : Fin ℓ} {k : Fin n}
    (hget : sorted[i.1 * ℓ + t.1]? = some k) :
    k ∈ sortedGroupsOfList ℓ sorted i := by
  simp only [sortedGroupsOfList, List.mem_toFinset]
  rw [List.mem_iff_getElem]
  have hlt : i.1 * ℓ + t.1 < sorted.length := (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨t.1, ?_, ?_⟩
  · simp only [List.length_take, List.length_drop]; omega
  · simp only [List.getElem_take, List.getElem_drop]
    exact (List.getElem?_eq_some_iff.mp hget).2

/-- Every `k ∈ sortedGroupsOfList ℓ sorted i` appears at `sorted[i.1 * ℓ + t.1]?` for some
`t : Fin ℓ`. -/
theorem exists_getElem?_of_mem_sortedGroupsOfList {n ℓ : ℕ} {sorted : List (Fin n)}
    {i : Fin (blockCount n ℓ)} {k : Fin n}
    (hk : k ∈ sortedGroupsOfList ℓ sorted i) :
    ∃ t : Fin ℓ, sorted[i.1 * ℓ + t.1]? = some k := by
  simp only [sortedGroupsOfList, List.mem_toFinset] at hk
  obtain ⟨t, ht, hget⟩ := List.mem_iff_getElem.mp hk
  simp only [List.length_take, List.length_drop] at ht
  simp only [List.getElem_take, List.getElem_drop] at hget
  have hlt : i.1 * ℓ + t < sorted.length := by omega
  have ht_lt : t < ℓ := by omega
  exact ⟨⟨t, ht_lt⟩, by rw [List.getElem?_eq_getElem hlt, hget]⟩

/-- Verify that `sortedGroupsOfList ℓ (List.mergeSort ...)` is a valid `IsSortedGroupDecomp`
of size `≤ ℓ` for `a : Fin n → ℤ`. -/
theorem isSortedGroupDecomp_sortedGroupsOfList {n ℓ : ℕ} (hn : 0 < n) (hℓ : 0 < ℓ)
    (a : Fin n → ℤ) :
    IsSortedGroupDecomp a
      (sortedGroupsOfList ℓ ((List.finRange n).mergeSort (fun p q => decide (a p ≤ a q)))) ℓ := by
  classical
  set sorted := (List.finRange n).mergeSort (fun p q => decide (a p ≤ a q))
  have hperm : sorted.Perm (List.finRange n) := List.mergeSort_perm _ _
  have hlen : sorted.length = n := by rw [hperm.length_eq, List.length_finRange]
  have hpair : sorted.Pairwise (fun p q => decide (a p ≤ a q) = true) :=
    List.pairwise_mergeSort (fun p q r hpq hqr => by
      simp only [decide_eq_true_eq] at hpq hqr ⊢; exact hpq.trans hqr)
      (fun p q => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (a p) (a q)) _
  refine ⟨?_, ?_, ?_⟩
  · intro q
    have hmem : q ∈ sorted := hperm.mem_iff.mpr (List.mem_finRange q)
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
    have hcov : n ≤ blockCount n ℓ * ℓ := le_blockCount_mul hn hℓ
    let bi : Fin (blockCount n ℓ) :=
      ⟨idx / ℓ, (Nat.div_lt_iff_lt_mul hℓ).mpr (lt_of_lt_of_le (hlen ▸ hidx) hcov)⟩
    refine ⟨bi, ?_⟩
    simp only [sortedGroupsOfList, List.mem_toFinset]
    rw [List.mem_iff_getElem]
    refine ⟨idx % ℓ, ?_, ?_⟩
    · simp only [List.length_take, List.length_drop, bi]
      have h1 : idx / ℓ * ℓ + idx % ℓ = idx := by
        have := Nat.div_add_mod' idx ℓ; omega
      have h2 : idx % ℓ < ℓ := Nat.mod_lt idx hℓ
      omega
    · simp only [List.getElem_take, List.getElem_drop, bi]
      have h1 : idx / ℓ * ℓ + idx % ℓ = idx := by
        have := Nat.div_add_mod' idx ℓ; omega
      simpa [h1] using hget
  · intro i
    dsimp only [sortedGroupsOfList]
    exact (List.toFinset_card_le _).trans (List.length_take_le _ _)
  · intro i j hij p q hp hq
    simp only [sortedGroupsOfList, List.mem_toFinset] at hp hq
    obtain ⟨tp, htp, hp_eq⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨tq, htq, hq_eq⟩ := List.mem_iff_getElem.mp hq
    simp only [List.length_take, List.length_drop] at htp htq
    simp only [List.getElem_take, List.getElem_drop] at hp_eq hq_eq
    have hlt_p : i.1 * ℓ + tp < sorted.length := by omega
    have hlt_q : j.1 * ℓ + tq < sorted.length := by omega
    have htp_lt : tp < ℓ := by omega
    have hidx_lt : i.1 * ℓ + tp < j.1 * ℓ + tq := by
      have hmul : i.1 * ℓ + ℓ ≤ j.1 * ℓ := by
        simpa [Nat.add_mul] using Nat.mul_le_mul_right ℓ (show i.1 + 1 ≤ j.1 from hij)
      omega
    have hrel := List.pairwise_iff_getElem.mp hpair (i.1 * ℓ + tp) (j.1 * ℓ +
      tq) hlt_p hlt_q hidx_lt
    simp only [decide_eq_true_eq] at hrel
    rwa [hp_eq, hq_eq] at hrel

/-- **Algorithm 4** (`\label{fig: algo4}`, `main.tex:1060-1113`): computes the $(\min,+)$ vector
convolution of `a` and `b` when `b` has at most `h` distinct values, using `List.mergeSortM`
($O(n \log n)$ comparisons via `liftUnitStep`), $\sqrt{n}$-size sorted groups of `a`, `h * ⌈n/ℓ⌉`
Boolean vector convolutions, and brute-force scan inside the minimum active group. -/
def algo4 {Q : Type → Type} {n h : ℕ} (tick : FreeM Q Unit)
    (bconv : (Fin n → Bool) → (Fin n → Bool) → FreeM Q (Fin (2 * n - 1) → Bool))
    (a b : Fin n → ℤ) : FreeM Q (Fin (2 * n - 1) → WithTop ℤ) := do
  let ℓ := sqrtBlockSize n
  let g := blockCount n ℓ
  let sorted ← liftUnitStep tick
    (List.mergeSortM (List.finRange n)
      (fun p q => do UnitStep.doTick; pure (decide (a p ≤ a q))))
  let G : Fin g → Finset (Fin n) := sortedGroupsOfList ℓ sorted
  let Db ← uniformDecompQ tick h b
  let a_bool ← tabulate g fun i => tabulate n fun q => do tick; pure (charVec (G i) q)
  let b_bool ← tabulate h fun j => tabulate n fun q => do tick; pure (charVec (Db j) q)
  foldFinM h
    (fun j c₁ => do
      let d ← tabulate g fun i => bconv (a_bool i) (b_bool j)
      tabulate (2 * n - 1) fun k => do
        let bi ← foldFinM g
          (fun i cur => do tick; pure (if cur.isNone && d i k then some i else cur))
          none
        match bi with
        | none => pure (c₁ k)
        | some i =>
          let best ← foldFinM ℓ
            (fun t cur => do
              tick
              let pos := i.1 * ℓ + t.1
              match sorted[pos]? with
              | none => pure cur
              | some q =>
                if hq : q ∈ convIndexSet n k then
                  if b_bool j (convMate hq) then
                    pure (match cur with
                      | none => some (a q + b (convMate hq))
                      | some v => some (min v (a q + b (convMate hq))))
                  else pure cur
                else pure cur)
            none
          pure (match best with | none => c₁ k | some v => min (c₁ k) (WithTop.some v)))
    (fun _ => ⊤)

/-- **Algorithm 4 (when `a` has `≤ h` distinct values)** (`main.tex:1163-1165`). -/
def algo4Symm {Q : Type → Type} {n h : ℕ} (tick : FreeM Q Unit)
    (bconv : (Fin n → Bool) → (Fin n → Bool) → FreeM Q (Fin (2 * n - 1) → Bool))
    (a b : Fin n → ℤ) : FreeM Q (Fin (2 * n - 1) → WithTop ℤ) :=
  algo4 (h := h) tick bconv b a

/-- **Theorem 5 (`b` has `≤ h` distinct values, correctness)** (`\label{theo: group}`,
`main.tex:1153-1199`). -/
theorem eval_algo4_b_bounded {Q : Type → Type} {n h : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {bconv : (Fin n → Bool) → (Fin n → Bool) → FreeM Q (Fin (2 * n - 1) → Bool)}
    (hbconv : ∀ x y, (bconv x y).eval oracle = boolConv x y)
    (a b : Fin n → ℤ) (hb : HasDistinctValueBound b h) :
    (algo4 (h := h) tick bconv a b).eval oracle =
      fun k => WithTop.some (intMinPlusConv a b k) := by
  classical
  set ℓ := sqrtBlockSize n
  set g := blockCount n ℓ
  set sorted := (List.finRange n).mergeSort (fun p q => decide (a p ≤ a q))
  let G : Fin g → Finset (Fin n) := sortedGroupsOfList ℓ sorted
  let Db : Fin h → Finset (Fin n) := uniformDecompPure h b
  have hDb : IsUniformDecomp b Db := uniformDecompPure_spec hb
  let scanVal (j : Fin h) (k : Fin (2 * n - 1)) (i : Fin g) : Option ℤ :=
    foldFin ℓ
      (fun t cur =>
        match sorted[i.1 * ℓ + t.1]? with
        | none => cur
        | some q =>
          if hq : q ∈ convIndexSet n k then
            if charVec (Db j) (convMate hq) then
              match cur with
              | none => some (a q + b (convMate hq))
              | some v => some (min v (a q + b (convMate hq)))
            else cur
          else cur)
      none
  let stepOpt (j : Fin h) (k : Fin (2 * n - 1)) : Option ℤ :=
    match firstSomeFin (fun i : Fin g => boolConv (charVec (G i)) (charVec (Db j)) k) with
    | none => none
    | some i => scanVal j k i
  have heval_fold : (algo4 (h := h) tick bconv a b).eval oracle =
      foldFin h (fun j c₁ => updateVecWithOption (stepOpt j) c₁) (fun _ => ⊤) := by
    simp only [algo4, FreeM.eval_bind, eval_liftUnitStep, eval_mergeSortM, eval_uniformDecompQ,
      eval_tabulate, FreeM.eval_pure]
    refine eval_foldFinM oracle h _ _ (fun j c₁ => ?_) _
    simp only [FreeM.eval_bind, eval_tabulate, hbconv]
    funext k
    rw [eval_foldFinM oracle g _ _
      (fun _ _ => by simp only [FreeM.eval_bind, FreeM.eval_pure]; rfl) none, foldFin_firstSome]
    cases hf : firstSomeFin (fun i : Fin g => boolConv (charVec (G i)) (charVec (Db j)) k) with
    | none => simp [updateVecWithOption, stepOpt, hf]
    | some i =>
      simp only [FreeM.eval_bind, FreeM.eval_pure, updateVecWithOption, stepOpt, hf]
      rw [eval_foldFinM oracle ℓ _
        (fun t cur =>
          match sorted[i.1 * ℓ + t.1]? with
          | none => cur
          | some q =>
            if hq : q ∈ convIndexSet n k then
              if charVec (Db j) (convMate hq) then
                match cur with
                | none => some (a q + b (convMate hq))
                | some v => some (min v (a q + b (convMate hq)))
              else cur
            else cur)
        (fun t cur => by
          simp only [FreeM.eval_bind]
          cases sorted[i.1 * ℓ + t.1]? with
          | none => rfl
          | some q =>
            dsimp only
            by_cases hq : q ∈ convIndexSet n k
            · simp only [hq, ↓reduceDIte]
              cases charVec (Db j) (convMate hq) <;> rfl
            · simp only [hq, ↓reduceDIte]
              rfl)
        none]
  funext k
  have hn : 0 < n := by have := k.2; omega
  have hG : IsSortedGroupDecomp a G ℓ :=
    isSortedGroupDecomp_sortedGroupsOfList hn (sqrtBlockSize_pos n) a
  have hscan_spec : ∀ (j : Fin h) (i : Fin g),
      (∀ x, scanVal j k i = some x →
        ∃ (q : Fin n) (hq : q ∈ convIndexSet n k),
          q ∈ G i ∧ convMate hq ∈ Db j ∧ x = a q + b (convMate hq)) ∧
      (∀ (q : Fin n) (hq : q ∈ convIndexSet n k), q ∈ G i → convMate hq ∈ Db j →
        ∃ x, scanVal j k i = some x ∧ x ≤ a q + b (convMate hq)) := by
    intro j i
    let ft : Fin ℓ → Option ℤ := fun t =>
      match sorted[i.1 * ℓ + t.1]? with
      | none => none
      | some q =>
        if hq : q ∈ convIndexSet n k then
          if charVec (Db j) (convMate hq) then some (a q + b (convMate hq)) else none
        else none
    have hstep_eq : scanVal j k i =
        foldFin ℓ (fun t cur =>
          match ft t with
          | none => cur
          | some w => match cur with | none => some w | some v => some (min v w)) none := by
      dsimp only [scanVal, ft]
      congr 1; funext t cur
      cases sorted[i.1 * ℓ + t.1]? with
      | none => rfl
      | some q =>
        dsimp only
        by_cases hq : q ∈ convIndexSet n k
        · simp only [hq, ↓reduceDIte]
          cases charVec (Db j) (convMate hq) <;> rfl
        · simp only [hq, ↓reduceDIte]
    obtain ⟨h1, _, h3⟩ := foldFin_option_min_spec ft none
    rw [hstep_eq]
    constructor
    · intro x hx
      rcases h1 x hx with hnone | ⟨t, ht⟩
      · cases hnone
      · dsimp only [ft] at ht
        cases hget : sorted[i.1 * ℓ + t.1]? with
        | none => simp [hget] at ht
        | some q =>
          rw [hget] at ht
          by_cases hq : q ∈ convIndexSet n k
          · simp only [hq, ↓reduceDIte] at ht
            by_cases hbm : charVec (Db j) (convMate hq) = true
            · simp only [hbm, ↓reduceIte, Option.some.injEq] at ht
              have hqG : q ∈ G i := mem_sortedGroupsOfList_of_getElem? hget
              exact ⟨q, hq, hqG, by simpa using hbm, ht.symm⟩
            · simp [hbm] at ht
          · simp [hq] at ht
    · intro q hq hqG hqB
      obtain ⟨t, hget⟩ := exists_getElem?_of_mem_sortedGroupsOfList hqG
      have hft : ft t = some (a q + b (convMate hq)) := by
        dsimp only [ft]; rw [hget]; simp [hq, hqB]
      exact h3 t _ hft
  rw [heval_fold]
  have hvec : ∀ (m : ℕ) (H : Fin m → Fin (2 * n - 1) → Option ℤ) (c₀ : Fin (2 * n - 1) → WithTop ℤ),
      foldFin m (fun j c => updateVecWithOption (H j) c) c₀ k =
      foldFin m (fun j v =>
        match H j k with | none => v | some x => min v (WithTop.some x)) (c₀ k) := by
    intro m
    induction m with
    | zero => intros; simp only [foldFin_zero]
    | succ m ih => intro H c₀; simp only [foldFin_succ]; rw [ih]; rfl
  rw [hvec]
  refine le_antisymm ?_ ?_
  · obtain ⟨q, hq, hqk⟩ := exists_eq_intMinPlusConv a b k
    obtain ⟨j, hqj⟩ := hDb.1 (convMate hq)
    obtain ⟨i, hqi⟩ := hG.1 q
    have hhit : boolConv (charVec (G i)) (charVec (Db j)) k = true := by
      rw [boolConv_eq_true_iff]
      exact ⟨q, hq, by simp [hqi], by simp [hqj]⟩
    cases hf : firstSomeFin (fun i : Fin g => boolConv (charVec (G i)) (charVec (Db j)) k) with
    | none =>
      have := (firstSomeFin_eq_none_iff _).mp hf i
      rw [hhit] at this; exact Bool.noConfusion this
    | some m =>
      obtain ⟨hdm, hm_min⟩ := firstSomeFin_eq_some_spec hf
      rw [boolConv_eq_true_iff] at hdm
      obtain ⟨q₁, hq₁, hq₁G, hq₁B⟩ := hdm
      simp only [charVec_eq_true_iff] at hq₁G hq₁B
      obtain ⟨x, hx_eq, _⟩ := (hscan_spec j m).2 q₁ hq₁ hq₁G hq₁B
      obtain ⟨q₀, hq₀, hq₀G, hq₀B, hx_val⟩ := (hscan_spec j m).1 x hx_eq
      have hq₀_min : ∀ (q' : Fin n) (hq' : q' ∈ convIndexSet n k),
          q' ∈ G m → convMate hq' ∈ Db j →
          a q₀ + b (convMate hq₀) ≤ a q' + b (convMate hq') := by
        intro q' hq' hq'G hq'B
        obtain ⟨x', hx'_eq, hx'_le⟩ := (hscan_spec j m).2 q' hq' hq'G hq'B
        rw [hx_eq] at hx'_eq
        have heq := Option.some.inj hx'_eq
        linarith
      have hrem5 := remark5_sorted_groups a b k hG (hDb.2 j)
        ⟨q₁, hq₁, hq₁G, hq₁B⟩
        (fun i' ⟨q', hq', hq'G, hq'B⟩ => hm_min i' (by
          rw [boolConv_eq_true_iff]; exact ⟨q', hq', by simp [hq'G], by simp [hq'B]⟩))
        hq₀ hq₀G hq₀B hq₀_min q hq hqj
      have hstep : stepOpt j k = some x := by simp [stepOpt, hf, hx_eq]
      exact (foldFin_min_le_of_some (fun j => stepOpt j k) _ hstep).trans
        (WithTop.coe_le_coe.mpr (by rw [hx_val, ← hqk]; exact hrem5))
  · refine le_foldFin_min (fun j => stepOpt j k) ⊤ _ le_top fun j x hx => ?_
    dsimp only [stepOpt] at hx
    cases hf : firstSomeFin (fun i : Fin g => boolConv (charVec (G i)) (charVec (Db j)) k) with
    | none => simp [hf] at hx
    | some i =>
      rw [hf] at hx
      obtain ⟨q, hq, _, _, hxeq⟩ := (hscan_spec j i).1 x hx
      rw [hxeq]
      exact WithTop.coe_le_coe.mpr (intMinPlusConv_le a b k hq)

/-- **Theorem 5 (`a` has `≤ h` distinct values, correctness)** (`\label{theo: group}`,
`main.tex:1153-1165`). -/
theorem eval_algo4_a_bounded {Q : Type → Type} {n h : ℕ}
    (oracle : {ι : Type} → Q ι → ι) (tick : FreeM Q Unit)
    {bconv : (Fin n → Bool) → (Fin n → Bool) → FreeM Q (Fin (2 * n - 1) → Bool)}
    (hbconv : ∀ x y, (bconv x y).eval oracle = boolConv x y)
    (a b : Fin n → ℤ) (ha : HasDistinctValueBound a h) :
    (algo4Symm (h := h) tick bconv a b).eval oracle =
      fun k => WithTop.some (intMinPlusConv a b k) := by
  rw [algo4Symm, eval_algo4_b_bounded oracle tick hbconv b a ha, intMinPlusConv_comm]

/-- **Theorem 5 (generic cost bound)** (`\label{theo: group}`, `main.tex:1186-1198`):
at most `2 h √n` Boolean convolutions plus `O(n log n + h n^(3/2))` elementary ticks. -/
theorem cost_algo4_le {Q : Type → Type} {n h : ℕ} (hn : 0 < n) (hh : 0 < h)
    (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → ℝ)
    (tick : FreeM Q Unit) {ct τ : ℝ} (hct : 0 ≤ ct) (hτ : 0 ≤ τ)
    (htick : tick.cost oracle weight ≤ ct)
    {bconv : (Fin n → Bool) → (Fin n → Bool) → FreeM Q (Fin (2 * n - 1) → Bool)}
    (hbconv : ∀ x y, (bconv x y).cost oracle weight ≤ τ) (a b : Fin n → ℤ) :
    (algo4 (h := h) tick bconv a b).cost oracle weight ≤
      2 * (h : ℝ) * Real.sqrt (n : ℝ) * τ +
        ((n : ℝ) * (Nat.clog 2 n : ℝ) + 14 * (h : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) * ct := by
  set ℓ := sqrtBlockSize n
  set g := blockCount n ℓ
  have hℓ_le : (ℓ : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := sqrtBlockSize_le_two_sqrt hn
  have hg_le : (g : ℝ) ≤ 2 * Real.sqrt (n : ℝ) :=
    (Nat.cast_le.mpr (blockCount_le_sqrtBlockSize hn)).trans hℓ_le
  rw [algo4, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind, FreeM.cost_bind]
  simp only [cost_tabulate]
  have hsort_cost : (liftUnitStep tick
      (List.mergeSortM (List.finRange n)
        (fun p q => do UnitStep.doTick; pure (decide (a p ≤ a q))))).cost oracle weight ≤
      (n : ℝ) * (Nat.clog 2 n : ℝ) * ct := by
    have hq := mergeSortM_countQueries_le UnitStep.honest (List.finRange n)
      (fun p q => do UnitStep.doTick; pure (decide (a p ≤ a q)))
      (fun _ _ => by simp [FreeM.countQueries_lift])
    simp only [List.length_finRange] at hq
    refine (cost_liftUnitStep_le oracle weight tick htick _).trans ?_
    have hqr : ((List.mergeSortM (List.finRange n)
        (fun p q => do UnitStep.doTick; pure (decide (a p ≤ a q)))).countQueries
          UnitStep.honest : ℝ) ≤ (n : ℝ) * (Nat.clog 2 n : ℝ) := by exact_mod_cast hq
    exact mul_le_mul_of_nonneg_right hqr hct
  have hU_cost : (uniformDecompQ tick h b).cost oracle weight ≤
      2 * (h : ℝ) * (n : ℝ) * ct := cost_uniformDecompQ_le oracle weight tick htick h b
  let sorted_v := (liftUnitStep tick
    (List.mergeSortM (List.finRange n)
      (fun p q => do UnitStep.doTick; pure (decide (a p ≤ a q))))).eval oracle
  let G_v : Fin g → Finset (Fin n) := sortedGroupsOfList ℓ sorted_v
  let Db_v := (uniformDecompQ tick h b).eval oracle
  have ha_cost : ∑ _i : Fin g, ∑ _q : Fin n,
      (do tick; pure (charVec (G_v _i) _q)).cost oracle weight ≤ (g : ℝ) * (n : ℝ) * ct := by
    calc _ ≤ ∑ _i : Fin g, ∑ _q : Fin n, ct :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
            simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
      _ = (g : ℝ) * (n : ℝ) * ct := by simp; ring
  have hb_cost : ∑ _j : Fin h, ∑ _q : Fin n,
      (do tick; pure (charVec (Db_v _j) _q)).cost oracle weight ≤ (h : ℝ) * (n : ℝ) * ct := by
    calc _ ≤ ∑ _j : Fin h, ∑ _q : Fin n, ct :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
            simpa [FreeM.cost_bind, FreeM.cost_pure] using htick
      _ = (h : ℝ) * (n : ℝ) * ct := by simp; ring
  have h2n : ((2 * n - 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : 2 * n - 1 ≤ 2 * n := Nat.sub_le _ _
    exact_mod_cast this
  let ab := (tabulate g fun i => tabulate n fun q => do tick; pure (charVec (G_v i) q)).eval oracle
  let bb := (tabulate h fun j => tabulate n fun q => do tick; pure (charVec (Db_v j) q)).eval oracle
  let fouter : Fin h → (Fin (2 * n - 1) → WithTop ℤ) → FreeM Q (Fin (2 * n - 1) → WithTop ℤ) :=
    fun j c₁ => do
      let d ← tabulate g fun i => bconv (ab i) (bb j)
      tabulate (2 * n - 1) fun k => do
        let bi ← foldFinM g
          (fun i cur => do tick; pure (if cur.isNone && d i k then some i else cur))
          none
        match bi with
        | none => pure (c₁ k)
        | some i =>
          let best ← foldFinM ℓ
            (fun t cur => do
              tick
              let pos := i.1 * ℓ + t.1
              match sorted_v[pos]? with
              | none => pure cur
              | some q =>
                if hq : q ∈ convIndexSet n k then
                  if bb j (convMate hq) then
                    pure (match cur with
                      | none => some (a q + b (convMate hq))
                      | some v => some (min v (a q + b (convMate hq))))
                  else pure cur
                else pure cur)
            none
          pure (match best with | none => c₁ k | some v => min (c₁ k) (WithTop.some v))
  have hfold_cost : (foldFinM h fouter (fun _ => ⊤)).cost oracle weight ≤
      (h : ℝ) * ((g : ℝ) * τ + ((2 * n - 1 : ℕ) : ℝ) * (((g : ℝ) + (ℓ : ℝ)) * ct)) := by
    have hstep := cost_foldFinM_le oracle weight h fouter
      ((g : ℝ) * τ + ((2 * n - 1 : ℕ) : ℝ) * (((g : ℝ) + (ℓ : ℝ)) * ct))
      (fun j c₁ => by
        dsimp only [fouter]
        rw [FreeM.cost_bind, cost_tabulate, cost_tabulate]
        have hd : ∑ i : Fin g, (bconv (ab i) (bb j)).cost oracle weight ≤ (g : ℝ) * τ := by
          calc _ ≤ ∑ _i : Fin g, τ := Finset.sum_le_sum fun _ _ => hbconv _ _
            _ = (g : ℝ) * τ := by simp
        let d_v := (tabulate g fun i => bconv (ab i) (bb j)).eval oracle
        let kbody : Fin (2 * n - 1) → FreeM Q (WithTop ℤ) := fun k => do
          let bi ← foldFinM g
            (fun i (cur : Option (Fin g)) => do
              tick
              pure (if cur.isNone && d_v i k then some i else cur))
            none
          match bi with
          | none => pure (c₁ k)
          | some i =>
            let best ← foldFinM ℓ
              (fun t (cur : Option ℤ) => do
                tick
                match sorted_v[i.1 * ℓ + t.1]? with
                | none => pure cur
                | some q =>
                  if hq : q ∈ convIndexSet n k then
                    if bb j (convMate hq) then
                      pure (match cur with
                        | none => some (a q + b (convMate hq))
                        | some v => some (min v (a q + b (convMate hq))))
                    else pure cur
                  else pure cur)
              none
            pure (match best with | none => c₁ k | some v => min (c₁ k) (WithTop.some v))
        have hk : ∑ k : Fin (2 * n - 1), (kbody k).cost oracle weight ≤
            ((2 * n - 1 : ℕ) : ℝ) * (((g : ℝ) + (ℓ : ℝ)) * ct) := by
          have hk1 : ∀ k : Fin (2 * n - 1),
              (kbody k).cost oracle weight ≤ ((g : ℝ) + (ℓ : ℝ)) * ct := fun k => by
            dsimp only [kbody]
            rw [FreeM.cost_bind]
            let fb : Fin g → Option (Fin g) → FreeM Q (Option (Fin g)) :=
              fun i cur => do tick; pure (if cur.isNone && d_v i k then some i else cur)
            have hbi : (foldFinM g fb none).cost oracle weight ≤ (g : ℝ) * ct := by
              have := cost_foldFinM_le oracle weight g fb ct
                (fun _ _ => by simpa [fb, FreeM.cost_bind, FreeM.cost_pure] using htick) none
              simpa only [nsmul_eq_mul] using this
            let fscan (i : Fin g) : Fin ℓ → Option ℤ → FreeM Q (Option ℤ) :=
              fun t cur => do
                tick
                match sorted_v[i.1 * ℓ + t.1]? with
                | none => pure cur
                | some q =>
                  if hq : q ∈ convIndexSet n k then
                    if bb j (convMate hq) then
                      pure (match cur with
                        | none => some (a q + b (convMate hq))
                        | some v => some (min v (a q + b (convMate hq))))
                    else pure cur
                  else pure cur
            have hm : (match (foldFinM g fb none).eval oracle with
                | none => pure (c₁ k)
                | some i => do
                  let best ← foldFinM ℓ (fscan i) none
                  pure (match best with
                    | none => c₁ k
                    | some v => min (c₁ k) (WithTop.some v))).cost oracle weight ≤
                (ℓ : ℝ) * ct := by
              cases (foldFinM g fb none).eval oracle with
              | none => simp only [FreeM.cost_pure]; positivity
              | some i =>
                rw [FreeM.cost_bind, FreeM.cost_pure, add_zero]
                have := cost_foldFinM_le oracle weight ℓ (fscan i) ct
                  (fun t cur => by
                    dsimp only [fscan]
                    rw [FreeM.cost_bind]
                    cases sorted_v[i.1 * ℓ + t.1]? with
                    | none => simpa [FreeM.cost_pure] using htick
                    | some q =>
                      by_cases hq : q ∈ convIndexSet n k
                      · simp only [hq, ↓reduceDIte]
                        by_cases hb' : bb j (convMate hq) = true <;>
                          simpa [hb', FreeM.cost_pure] using htick
                      · simpa [hq, FreeM.cost_pure] using htick) none
                simpa only [nsmul_eq_mul] using this
            linarith
          calc _ ≤ ∑ _k : Fin (2 * n - 1), (((g : ℝ) + (ℓ : ℝ)) * ct) :=
                Finset.sum_le_sum fun k _ => hk1 k
            _ = ((2 * n - 1 : ℕ) : ℝ) * (((g : ℝ) + (ℓ : ℝ)) * ct) := by simp
        linarith) (fun _ => ⊤)
    simpa only [nsmul_eq_mul] using hstep
  have hsqrt_mul : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]; norm_num
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _)]; exact_mod_cast hn
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hn_le_32 : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
    calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
      _ ≤ (n : ℝ) * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left hsqrt1 (Nat.cast_nonneg _)
      _ = (n : ℝ) ^ (3 / 2 : ℝ) := hsqrt_mul
  have hconv_term : (h : ℝ) * ((g : ℝ) * τ) ≤ 2 * (h : ℝ) * Real.sqrt (n : ℝ) * τ := by
    have := mul_le_mul_of_nonneg_right hg_le hτ
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg h)
    linarith
  have hrest_ticks : 2 * (h : ℝ) * (n : ℝ) * ct + (g : ℝ) * (n : ℝ) * ct + (h : ℝ) * (n : ℝ) * ct +
      (h : ℝ) * (((2 * n - 1 : ℕ) : ℝ) * (((g : ℝ) + (ℓ : ℝ)) * ct)) ≤
      14 * (h : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * ct := by
    have hgl : (g : ℝ) + (ℓ : ℝ) ≤ 4 * Real.sqrt (n : ℝ) := by linarith
    have hgn : (g : ℝ) * (n : ℝ) ≤ 2 * (h : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
      calc (g : ℝ) * (n : ℝ) ≤ (2 * Real.sqrt (n : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hg_le (Nat.cast_nonneg _)
        _ = 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [← hsqrt_mul]; ring
        _ ≤ 2 * (h : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
          nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) by positivity]
    have h2n_gl : ((2 * n - 1 : ℕ) : ℝ) * ((g : ℝ) + (ℓ : ℝ)) ≤ 8 * (n : ℝ) ^ (3 / 2 : ℝ) := by
      calc ((2 * n - 1 : ℕ) : ℝ) * ((g : ℝ) + (ℓ : ℝ))
          ≤ (2 * (n : ℝ)) * (4 * Real.sqrt (n : ℝ)) :=
            mul_le_mul h2n hgl (by positivity) (by positivity)
        _ = 8 * ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = 8 * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [hsqrt_mul]
    have hhn : (h : ℝ) * (n : ℝ) ≤ (h : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hn_le_32 (Nat.cast_nonneg _)
    have hcomb : 2 * (h : ℝ) * (n : ℝ) + (g : ℝ) * (n : ℝ) + (h : ℝ) * (n : ℝ) +
        (h : ℝ) * (((2 * n - 1 : ℕ) : ℝ) * ((g : ℝ) + (ℓ : ℝ))) ≤
        14 * (h : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2n_gl (Nat.cast_nonneg h)
      nlinarith
    have := mul_le_mul_of_nonneg_right hcomb hct
    linarith
  linarith

/-- Unconditional FFT-backed Algorithm 4 (`b` has `≤ h` distinct values). -/
noncomputable def algo4FFT {n h : ℕ} (a b : Fin n → ℤ) :
    FreeM (SumQuery UnitStep (ArithQuery ℂ)) (Fin (2 * n - 1) → WithTop ℤ) :=
  algo4 (h := h) (SumQuery.liftInl .tick)
    (fun x y => (boolConvViaFFT n x y).liftM fun q => SumQuery.liftInr q) a b

/-- Unconditional FFT-backed Algorithm 4 (`a` has `≤ h` distinct values). -/
noncomputable def algo4SymmFFT {n h : ℕ} (a b : Fin n → ℤ) :
    FreeM (SumQuery UnitStep (ArithQuery ℂ)) (Fin (2 * n - 1) → WithTop ℤ) :=
  algo4Symm (h := h) (SumQuery.liftInl .tick)
    (fun x y => (boolConvViaFFT n x y).liftM fun q => SumQuery.liftInr q) a b

/-- **Theorem 5 (unconditional end-to-end FFT instantiation, `b` bounded)** (`\label{theo: group}`,
`main.tex:1153-1199`): `algo4FFT` computes the exact $(\min,+)$ convolution in
`71 * h * n^(3/2) * (log₂ n + 2)` total unit steps and complex arithmetic operations,
i.e., $\tilde{O}(h n^{1.5})$ time, strictly under standard Lean axioms. -/
theorem theorem5_fft_b_bounded {n h : ℕ} (hn : 0 < n) (hh : 0 < h)
    (a b : Fin n → ℤ) (hb : HasDistinctValueBound b h) :
    (algo4FFT (h := h) a b).eval honestUnitArith =
      (fun k => WithTop.some (intMinPlusConv a b k)) ∧
    (algo4FFT (h := h) a b).cost honestUnitArith (fun _ => (1 : ℝ)) ≤
      71 * (h : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
  refine ⟨eval_algo4_b_bounded honestUnitArith _
    (fun x y => by rw [eval_liftInr_honestUnitArith, eval_boolConvViaFFT]) a b hb, ?_⟩
  rw [algo4FFT]
  have hcost := cost_algo4_le (h := h) hn hh honestUnitArith (fun _ => (1 : ℝ))
    (SumQuery.liftInl .tick) (ct := 1) (τ := 28 * (n : ℝ) * (Nat.log 2 n + 2 : ℝ))
    zero_le_one (by positivity) (by simp [FreeM.cost_lift])
    (fun x y => by
      rw [cost_liftInr_honestUnitArith_one]
      exact_mod_cast countQueries_boolConvViaFFT_le ArithQuery.honest hn x y) a b
  have hsqrt_mul : (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (Nat.cast_nonneg n) (by norm_num)]; norm_num
  have h1 : 2 * (h : ℝ) * Real.sqrt (n : ℝ) * (28 * (n : ℝ) * (Nat.log 2 n + 2 : ℝ)) =
      56 * (h : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
    rw [← hsqrt_mul]; ring
  rw [h1, mul_one] at hcost
  have hclog : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n + 2 : ℝ) := by
    have : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two n).le
    have : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hlog1 : (1 : ℝ) ≤ (Nat.log 2 n + 2 : ℝ) := by
    have : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _; linarith
  have h2 : (n : ℝ) * (Nat.clog 2 n : ℝ) ≤
      (h : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
    have ha : (n : ℝ) * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) :=
      mul_le_mul hpow hclog (Nat.cast_nonneg _) (by positivity)
    have hb : (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) ≤
        (h : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) by positivity]
    linarith
  have h3 : 14 * (h : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) ≤
      14 * (h : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (h : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) by positivity]
  linarith

/-- **Theorem 5 (unconditional end-to-end FFT instantiation, `a` bounded)** (`\label{theo: group}`,
`main.tex:1153-1199`). -/
theorem theorem5_fft_a_bounded {n h : ℕ} (hn : 0 < n) (hh : 0 < h)
    (a b : Fin n → ℤ) (ha : HasDistinctValueBound a h) :
    (algo4SymmFFT (h := h) a b).eval honestUnitArith =
      (fun k => WithTop.some (intMinPlusConv a b k)) ∧
    (algo4SymmFFT (h := h) a b).cost honestUnitArith (fun _ => (1 : ℝ)) ≤
      71 * (h : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) * (Nat.log 2 n + 2 : ℝ) := by
  have h := theorem5_fft_b_bounded hn hh b a ha
  refine ⟨?_, h.2⟩
  rw [algo4SymmFFT, algo4Symm, ← algo4FFT, h.1, intMinPlusConv_comm]

/-! ### Joint Non-Vacuity Witness for Section 4 Theorems -/

/-- Unconditional non-degenerate joint-hypothesis witness for Section 4 (`n = 6`, Example 2
vectors): verifies both Theorem 4 (`algo3FFTMin`) and Theorem 5 (`algo4FFT`) on concrete
non-constant 6-dimensional integer vectors. -/
theorem section4_nonvacuity_witness :
    (algo3FFTMin example2VecA example2VecB example2VecADecomp example2VecBDecomp).eval
      honestUnitArith ⟨4, by decide⟩ = WithTop.some 11 ∧
    (algo4FFT (h := 6) example2VecA example2VecB).eval honestUnitArith ⟨4, by decide⟩ =
      WithTop.some 11 := by
  have h3 := (theorem4_fft_nondecr_nonincr (by decide : 0 < 6) (by decide : 0 < 3)
    (by decide : 0 < 2) example2VecA example2VecB example2_verified.1 example2_verified.2.1).1
  have h4 := (theorem5_fft_b_bounded (by decide : 0 < 6) (by decide : 0 < 6) example2VecA
    example2VecB (by
      exact (Finset.card_image_le (s := Finset.univ) (f := example2VecB)).trans
        (by simp))).1
  rw [congrFun h3 ⟨4, by decide⟩, congrFun h4 ⟨4, by decide⟩, example2_verified.2.2]
  exact ⟨rfl, rfl⟩

end Papers.arxiv_2309_01136
