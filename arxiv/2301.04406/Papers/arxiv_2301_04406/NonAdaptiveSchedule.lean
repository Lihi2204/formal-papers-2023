module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "A Note on Property
   Testing of the Binary Rank", arXiv:2301.04406, https://arxiv.org/abs/2301.04406. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04406.AdaptiveAnalysis

import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 4.2 (Part 1): Hyperbolic Query Schedule, Lemma `\ref{TDR}`, and Tape Simulation

Defines the hyperbolic query set `{(i, j) | (i + 1) * (j + 1) ≤ T}` of `Non-Adaptive-Test-Rank`
(Figure 2, `main.tex:472-495`), proves the harmonic query count bound
`∑_{i=1}^T ⌊T / i⌋ ≤ T (1 + log T)` (`main.tex:566-575`), proves **Lemma `\ref{TDR}`**
(`main.tex:498-562`, both the tight shifted invariant and the paper's verbatim corollary), and
proves deterministic equivalence between the hyperbolic table simulation `tapeLoopTable` and the
full-matrix tape execution `tapeLoopFull` for `t ≥ 2` and `T = 4 * \binom{d}{\le s} * 2^d * t^2`.
-/

public section

namespace Papers.arxiv_2301_04406

/-! ### Hyperbolic query schedule and harmonic size bound -/

/-- The hyperbolic index set `{(i, j) ∈ Fin T × Fin T | (i + 1) * (j + 1) ≤ T}` queried by
`Non-Adaptive-Test-Rank` (Figure 2, `main.tex:478-480`). -/
def hyperbolicPairs (T : ℕ) : Finset (Fin T × Fin T) :=
  Finset.univ.filter fun p : Fin T × Fin T ↦ (p.1.1 + 1) * (p.2.1 + 1) ≤ T

/-- Exact number of matrix entries queried by `Non-Adaptive-Test-Rank` for table parameter `T`. -/
def hyperbolicQueryCount (T : ℕ) : ℕ :=
  (hyperbolicPairs T).card

/-- Membership characterization of `hyperbolicPairs`. -/
theorem mem_hyperbolicPairs {T : ℕ} {p : Fin T × Fin T} :
    p ∈ hyperbolicPairs T ↔ (p.1.1 + 1) * (p.2.1 + 1) ≤ T := by
  simp [hyperbolicPairs]

/-- Exact divisor-sum formula for `hyperbolicQueryCount T`:
`#(hyperbolicPairs T) = ∑_{i=1}^T ⌊T / i⌋`. -/
theorem hyperbolicQueryCount_eq_sum_div (T : ℕ) :
    hyperbolicQueryCount T = ∑ i ∈ Finset.Icc 1 T, T / i := by
  have hfiber : (hyperbolicPairs T).card =
      ∑ i : Fin T, (Finset.univ.filter fun j : Fin T ↦ (i.1 + 1) * (j.1 + 1) ≤ T).card := by
    rw [hyperbolicPairs]
    have hbij : (Finset.univ.filter fun p : Fin T × Fin T ↦ (p.1.1 + 1) * (p.2.1 + 1) ≤ T) =
        Finset.univ.biUnion fun i : Fin T ↦
          (Finset.univ.filter fun j : Fin T ↦ (i.1 + 1) * (j.1 + 1) ≤ T).map
            ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro h
        exact ⟨i, j, h, rfl⟩
      · rintro ⟨i', j', h, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact h
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_map]
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_map] at hp₁ hp₂
      obtain ⟨j₁, _, rfl⟩ := hp₁
      obtain ⟨j₂, _, h⟩ := hp₂
      exact hne (Prod.mk.inj h).1.symm
  have hrow : ∀ i : Fin T,
      (Finset.univ.filter fun j : Fin T ↦ (i.1 + 1) * (j.1 + 1) ≤ T).card = T / (i.1 + 1) := by
    intro i
    have hdiv_le : T / (i.1 + 1) ≤ T := Nat.div_le_self T (i.1 + 1)
    let f : Fin (T / (i.1 + 1)) → Fin T := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hdiv_le⟩
    have hset : (Finset.univ.filter fun j : Fin T ↦ (i.1 + 1) * (j.1 + 1) ≤ T) =
        Finset.univ.map ⟨f, fun j₁ j₂ h ↦ Fin.ext (by simpa [f] using congrArg Fin.val h)⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hmul
        have hjlt : j.1 + 1 ≤ T / (i.1 + 1) :=
          (Nat.le_div_iff_mul_le (Nat.succ_pos i.1)).mpr (by rw [mul_comm]; exact hmul)
        exact ⟨⟨j.1, by omega⟩, Fin.ext rfl⟩
      · rintro ⟨j', rfl⟩
        have hle : j'.1 + 1 ≤ T / (i.1 + 1) := Nat.succ_le_of_lt j'.2
        have hmul := (Nat.le_div_iff_mul_le (Nat.succ_pos i.1)).mp hle
        rw [mul_comm] at hmul
        exact hmul
    rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hyperbolicQueryCount, hfiber]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ T / (k + 1)) T, Finset.range_eq_Ico,
    Finset.sum_Ico_add' (fun k ↦ T / k) 0 T (c := 1)]
  simp only [Finset.Ico_add_one_right_eq_Icc]

/-- **Hyperbolic query count bound (`main.tex:570-574`)**: for every `T ≥ 1`,
`hyperbolicQueryCount T ≤ T * (1 + log T)`. -/
theorem hyperbolicQueryCount_le {T : ℕ} (hT : 1 ≤ T) :
    (hyperbolicQueryCount T : ℝ) ≤ (T : ℝ) * (1 + Real.log T) := by
  rw [hyperbolicQueryCount_eq_sum_div, Nat.cast_sum]
  have hterm : ∀ i ∈ Finset.Icc 1 T, ((T / i : ℕ) : ℝ) ≤ (T : ℝ) * (i : ℝ)⁻¹ := fun i hi ↦ by
    have hi_pos : (0 : ℝ) < (i : ℝ) := by
      have := (Finset.mem_Icc.mp hi).1
      positivity
    rw [← div_eq_mul_inv]
    exact Nat.cast_div_le
  calc (∑ i ∈ Finset.Icc 1 T, ((T / i : ℕ) : ℝ))
      ≤ ∑ i ∈ Finset.Icc 1 T, (T : ℝ) * (i : ℝ)⁻¹ := Finset.sum_le_sum hterm
    _ = (T : ℝ) * ∑ i ∈ Finset.Icc 1 T, (i : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ = (T : ℝ) * (harmonic T : ℝ) := by
        congr 1
        simp [harmonic_eq_sum_Icc]
    _ ≤ (T : ℝ) * (1 + Real.log T) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log T) (by positivity)

/-- Canonical bijection enumerating the `hyperbolicQueryCount T` pairs in `hyperbolicPairs T`. -/
noncomputable def hyperbolicEquiv (T : ℕ) :
    hyperbolicPairs T ≃ Fin (hyperbolicQueryCount T) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hyperbolicQueryCount])

/-! ### Lemma `\ref{TDR}` bounds and hyperbolic table adequacy -/

/-- Tight upper bound on the row tape cursor `u` at the start of an iteration with `a = |X|` and
`b = |Y|` (`1 + (a + min a (b - 1) - 1) * t`). -/
def rowTapeUpper (t a b : ℕ) : ℕ :=
  1 + (a + min a (b - 1) - 1) * t

/-- Tight upper bound on the column tape cursor `w` at the start of an iteration with `a = |X|`
and `b = |Y|` (`1 + (b + min a b - 2) * t`). -/
def colTapeUpper (t a b : ℕ) : ℕ :=
  1 + (b + min a b - 2) * t

/-- Initial value `rowTapeUpper t 1 1 = 1`. -/
@[simp] theorem rowTapeUpper_one_one (t : ℕ) : rowTapeUpper t 1 1 = 1 := by
  simp [rowTapeUpper]

/-- Initial value `colTapeUpper t 1 1 = 1`. -/
@[simp] theorem colTapeUpper_one_one (t : ℕ) : colTapeUpper t 1 1 = 1 := by
  simp [colTapeUpper]

/-- **Lemma `\ref{TDR}` (`main.tex:498-562`), verbatim corollary**: for `t ≥ 1`, `a ≥ 1`, `b ≥ 1`,
`rowTapeUpper t a b ≤ (a + min a (b - 1)) * t` and `colTapeUpper t a b ≤ (b + min a b) * t`. -/
theorem rowTapeUpper_and_colTapeUpper_le_paper {t a b : ℕ} (ht : 1 ≤ t) (ha : 1 ≤ a)
    (hb : 1 ≤ b) :
    rowTapeUpper t a b ≤ (a + min a (b - 1)) * t ∧
      colTapeUpper t a b ≤ (b + min a b) * t := by
  have h1 : 1 ≤ a + min a (b - 1) := by omega
  have h2 : 2 ≤ b + min a b := by omega
  constructor
  · rw [rowTapeUpper]
    have hmul : (a + min a (b - 1) - 1) * t + t = (a + min a (b - 1)) * t := by
      have := Nat.sub_add_cancel h1
      calc (a + min a (b - 1) - 1) * t + t
          = ((a + min a (b - 1) - 1) + 1) * t := by ring
        _ = (a + min a (b - 1)) * t := by rw [this]
    omega
  · rw [colTapeUpper]
    have hmul : (b + min a b - 2) * t + 2 * t = (b + min a b) * t := by
      have := Nat.sub_add_cancel h2
      calc (b + min a b - 2) * t + 2 * t
          = ((b + min a b - 2) + 2) * t := by ring
        _ = (b + min a b) * t := by rw [this]
    omega

/-- Transition inequalities preserving `rowTapeUpper` and `colTapeUpper` across every branch of
`Adaptive-Test-Rank` (**Lemma `\ref{TDR}`**, `main.tex:502-562`). -/
private theorem tapeUpper_transitions {t a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (b ≤ a →
      rowTapeUpper t a b + t ≤ rowTapeUpper t (a + 1) b ∧
      colTapeUpper t a b ≤ colTapeUpper t (a + 1) b ∧
      rowTapeUpper t a b + t ≤ rowTapeUpper t a (b + 1) ∧
      colTapeUpper t a b + t ≤ colTapeUpper t a (b + 1)) ∧
    (a < b →
      rowTapeUpper t a b ≤ rowTapeUpper t a (b + 1) ∧
      colTapeUpper t a b + t ≤ colTapeUpper t a (b + 1) ∧
      rowTapeUpper t a b + t ≤ rowTapeUpper t (a + 1) b ∧
      colTapeUpper t a b + t ≤ colTapeUpper t (a + 1) b) ∧
    (rowTapeUpper t a b + t ≤ rowTapeUpper t (a + 1) (b + 1) ∧
      colTapeUpper t a b + t ≤ colTapeUpper t (a + 1) (b + 1)) := by
  have hmul_add : ∀ x y : ℕ, x + 1 ≤ y → 1 + x * t + t ≤ 1 + y * t := fun x y hxy ↦ by
    have : (x + 1) * t ≤ y * t := Nat.mul_le_mul_right t hxy
    nlinarith
  have hmul_le : ∀ x y : ℕ, x ≤ y → 1 + x * t ≤ 1 + y * t := fun x y hxy ↦ by
    have : x * t ≤ y * t := Nat.mul_le_mul_right t hxy
    omega
  refine ⟨fun hge ↦ ⟨?_, ?_, ?_, ?_⟩, fun hlt ↦ ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact hmul_add _ _ (by omega)
  · exact hmul_le _ _ (by omega)
  · exact hmul_add _ _ (by omega)
  · exact hmul_add _ _ (by omega)
  · exact hmul_le _ _ (by omega)
  · exact hmul_add _ _ (by omega)
  · exact hmul_add _ _ (by omega)
  · exact hmul_add _ _ (by omega)
  · exact hmul_add _ _ (by omega)
  · exact hmul_add _ _ (by omega)

/-- **Hyperbolic table adequacy bound (`main.tex:566-570`)**: for `t ≥ 2`, `a ≥ 1`, `b ≥ 1`, and
`a * b ≤ B`, every entry accessed during the iteration `(a, b)` satisfies
`(rowTapeUpper t a b + t) * (colTapeUpper t a b + t) ≤ 4 * B * t ^ 2`. -/
theorem hyperbolic_step_bound {B t a b : ℕ} (ht : 2 ≤ t) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a * b ≤ B) :
    (rowTapeUpper t a b + t) * (colTapeUpper t a b + t) ≤ 4 * B * t ^ 2 := by
  by_cases hge : b ≤ a
  · have hu : rowTapeUpper t a b + t ≤ 2 * a * t := by
      rw [rowTapeUpper]
      have hmin' : a + min a (b - 1) - 1 + 1 ≤ 2 * a - 1 := by omega
      have h1' : (a + min a (b - 1) - 1 + 1) * t ≤ (2 * a - 1) * t :=
        Nat.mul_le_mul_right t hmin'
      have h2 : (2 * a - 1) * t + t = 2 * a * t := by
        have : 1 ≤ 2 * a := by omega
        calc (2 * a - 1) * t + t = ((2 * a - 1) + 1) * t := by ring
          _ = 2 * a * t := by rw [Nat.sub_add_cancel this]
      have h4 : (a + min a (b - 1) - 1) * t + t = (a + min a (b - 1) - 1 + 1) * t := by ring
      omega
    have hw : colTapeUpper t a b + t ≤ 2 * b * t := by
      rw [colTapeUpper]
      have hmin : b + min a b - 2 + 1 = 2 * b - 1 := by omega
      have h1 : (b + min a b - 2) * t + t = (2 * b - 1) * t := by
        calc (b + min a b - 2) * t + t = (b + min a b - 2 + 1) * t := by ring
          _ = (2 * b - 1) * t := by rw [hmin]
      have h2 : (2 * b - 1) * t + t = 2 * b * t := by
        have : 1 ≤ 2 * b := by omega
        calc (2 * b - 1) * t + t = ((2 * b - 1) + 1) * t := by ring
          _ = 2 * b * t := by rw [Nat.sub_add_cancel this]
      omega
    calc (rowTapeUpper t a b + t) * (colTapeUpper t a b + t)
        ≤ (2 * a * t) * (2 * b * t) := Nat.mul_le_mul hu hw
      _ = 4 * (a * b) * t ^ 2 := by ring
      _ ≤ 4 * B * t ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hab)
  · have hlt : a < b := Nat.lt_of_not_ge hge
    set k := b - a
    have hk : 1 ≤ k := by omega
    have hb_eq : b = a + k := by omega
    have hu : rowTapeUpper t a b + t = 1 + 2 * a * t := by
      rw [rowTapeUpper]
      have hmin : a + min a (b - 1) - 1 = 2 * a - 1 := by omega
      rw [hmin]
      have h1 : 1 ≤ 2 * a := by omega
      have h2 : (2 * a - 1) * t + t = 2 * a * t := by
        calc (2 * a - 1) * t + t = ((2 * a - 1) + 1) * t := by ring
          _ = 2 * a * t := by rw [Nat.sub_add_cancel h1]
      omega
    have hw : colTapeUpper t a b + t = 1 + (2 * a + k - 1) * t := by
      rw [colTapeUpper]
      have hmin : b + min a b - 2 = 2 * a + k - 2 := by omega
      rw [hmin]
      have h2 : (2 * a + k - 2) * t + t = (2 * a + k - 1) * t := by
        have hsub : 2 * a + k - 2 + 1 = 2 * a + k - 1 := by omega
        calc (2 * a + k - 2) * t + t = (2 * a + k - 2 + 1) * t := by ring
          _ = (2 * a + k - 1) * t := by rw [hsub]
      omega
    rw [hu, hw]
    have hprod : (1 + 2 * a * t) * (1 + (2 * a + k - 1) * t) ≤ 4 * (a * b) * t ^ 2 := by
      set m := 2 * a + k - 1
      have hlt_z : ((1 + 2 * a * t) * (1 + m * t) : ℤ) ≤ (4 * (a * (a + k)) * t ^ 2 : ℤ) := by
        have hmz : (m : ℤ) = 2 * a + k - 1 := by omega
        rw [hmz]
        have ha1 : (1 : ℤ) ≤ a := by omega
        have hk1 : (1 : ℤ) ≤ k := by omega
        have ht2 : (2 : ℤ) ≤ t := by omega
        have hdiff : (4 * ((a : ℤ) * (a + k)) * t ^ 2) -
            (1 + 2 * a * t) * (1 + (2 * a + k - 1) * t) =
            (2 * (a : ℤ) * k + 2 * a) * (t ^ 2 - 2 * t) + (4 * a * k - k) * t + (t - 1) := by ring
        have hp1 : 0 ≤ (2 * (a : ℤ) * k + 2 * a) * (t ^ 2 - 2 * t) := by
          have hA : (0 : ℤ) ≤ 2 * a * k + 2 * a := by nlinarith
          have hT : (0 : ℤ) ≤ t ^ 2 - 2 * t := by nlinarith
          exact mul_nonneg hA hT
        have hp2 : 0 ≤ (4 * (a : ℤ) * k - k) * t := by
          have hAK : (0 : ℤ) ≤ 4 * a * k - k := by nlinarith
          exact mul_nonneg hAK (by omega)
        linarith
      have hlt_n : (1 + 2 * a * t) * (1 + m * t) ≤ 4 * (a * (a + k)) * t ^ 2 := by
        exact_mod_cast hlt_z
      rwa [← hb_eq] at hlt_n
    exact hprod.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hab))

/-! ### Tape-driven simulation of `Adaptive-Test-Rank` -/

/-- Safely read slot `u` of a length-`T` tape (falling back to index `0` if `u ≥ T`). -/
def readTape {T n' : ℕ} (hT : 0 < T) (tape : Fin T → Fin (n' + 1)) (u : ℕ) :
    Fin (n' + 1) :=
  if h : u < T then tape ⟨u, h⟩ else tape ⟨0, hT⟩

/-- Reading slot `u < T` from `tape` returns `tape ⟨u, h⟩`. -/
theorem readTape_of_lt {T n' : ℕ} (hT : 0 < T) (tape : Fin T → Fin (n' + 1)) {u : ℕ}
    (hu : u < T) : readTape hT tape u = tape ⟨u, hu⟩ := by
  simp [readTape, hu]

/-- Safely convert `u : ℕ` to `Fin T` (falling back to `0` if `u ≥ T`). -/
private def finTape {T : ℕ} (hT : 0 < T) (u : ℕ) : Fin T :=
  if h : u < T then ⟨u, h⟩ else ⟨0, hT⟩

/-- Table-driven row search using lookup oracle `O : Fin T → Fin T → Bool` and column tape
positions `colPos`. Returns `(Sum.inl (idx, rbits) | Sum.inr failed, nextU)`. -/
private def tapeSearchRowTable {T n' m' : ℕ} (hT : 0 < T) (O : Fin T → Fin T → Bool)
    (R : Fin T → Fin (n' + 1)) (st : SubmatrixState (n' + 1) (m' + 1))
    (colPos : List (Fin T)) :
    ℕ → ℕ → (Sum (Fin T × List Bool) (List (Fin T × List Bool))) × ℕ
  | u, 0 => (Sum.inr [], u)
  | u, k + 1 =>
      let idx := finTape hT u
      let rbits := colPos.map fun j ↦ O idx j
      if isNewRowBits st rbits then
        (Sum.inl (idx, rbits), u + 1)
      else
        match tapeSearchRowTable hT O R st colPos (u + 1) k with
        | (Sum.inl found, u') => (Sum.inl found, u')
        | (Sum.inr rest, u') => (Sum.inr ((idx, rbits) :: rest), u')

/-- Table-driven column search using lookup oracle `O : Fin T → Fin T → Bool` and row tape
positions `rowPos`. -/
private def tapeSearchColTable {T n' m' : ℕ} (hT : 0 < T) (O : Fin T → Fin T → Bool)
    (C : Fin T → Fin (m' + 1)) (st : SubmatrixState (n' + 1) (m' + 1))
    (rowPos : List (Fin T)) :
    ℕ → ℕ → (Sum (Fin T × List Bool) (List (Fin T × List Bool))) × ℕ
  | w, 0 => (Sum.inr [], w)
  | w, k + 1 =>
      let idx := finTape hT w
      let cbits := rowPos.map fun i ↦ O i idx
      if isNewColBits st cbits then
        (Sum.inl (idx, cbits), w + 1)
      else
        match tapeSearchColTable hT O C st rowPos (w + 1) k with
        | (Sum.inl found, w') => (Sum.inl found, w')
        | (Sum.inr rest, w') => (Sum.inr ((idx, cbits) :: rest), w')

/-- Table-driven pair check (steps 21–23 of Figure 1) reading corner entries from `O`. -/
private def tapeSearchPairTable {T n' m' : ℕ} (O : Fin T → Fin T → Bool)
    (st : SubmatrixState (n' + 1) (m' + 1)) :
    List (Fin T × List Bool) → List (Fin T × List Bool) →
      Option (Fin T × List Bool × Fin T × List Bool × Bool)
  | [], _ => none
  | _, [] => none
  | (i, rbits) :: xs, (j, cbits) :: ys =>
      let v := O i j
      if isNewPairBits st rbits cbits v then
        some (i, rbits, j, cbits, v)
      else
        tapeSearchPairTable O st xs ys

/-- Table-driven main loop of `Non-Adaptive-Test-Rank` (Figure 2, `main.tex:484-495`). -/
noncomputable def tapeLoopTable {T n' m' : ℕ} (hT : 0 < T) (d s t : ℕ)
    (O : Fin T → Fin T → Bool) (R : Fin T → Fin (n' + 1)) (C : Fin T → Fin (m' + 1)) :
    ℕ → SubmatrixState (n' + 1) (m' + 1) → List (Fin T) → List (Fin T) → ℕ → ℕ → Bool
  | fuel, st, rowPos, colPos, u, w =>
      if st.rows.length * st.cols.length > binomLe d s * 2 ^ d then
        false
      else if !hasSmallRank st s d then
        false
      else
        match fuel with
        | 0 => false
        | fuel' + 1 =>
            if st.rows.length ≥ st.cols.length then
              match tapeSearchRowTable hT O R st colPos u t with
              | (Sum.inl (i, rbits), u') =>
                  tapeLoopTable hT d s t O R C fuel' (st.addRow (R i) rbits)
                    (i :: rowPos) colPos u' w
              | (Sum.inr xs, u') =>
                  match tapeSearchColTable hT O C st rowPos w t with
                  | (Sum.inl (j, cbits), w') =>
                      tapeLoopTable hT d s t O R C fuel' (st.addCol (C j) cbits)
                        rowPos (j :: colPos) u' w'
                  | (Sum.inr ys, w') =>
                      match tapeSearchPairTable O st xs ys with
                      | some (i, rbits, j, cbits, v) =>
                          tapeLoopTable hT d s t O R C fuel'
                            (st.addBoth (R i) rbits (C j) cbits v)
                            (i :: rowPos) (j :: colPos) u' w'
                      | none => true
            else
              match tapeSearchColTable hT O C st rowPos w t with
              | (Sum.inl (j, cbits), w') =>
                  tapeLoopTable hT d s t O R C fuel' (st.addCol (C j) cbits)
                    rowPos (j :: colPos) u w'
              | (Sum.inr ys, w') =>
                  match tapeSearchRowTable hT O R st colPos u t with
                  | (Sum.inl (i, rbits), u') =>
                      tapeLoopTable hT d s t O R C fuel' (st.addRow (R i) rbits)
                        (i :: rowPos) colPos u' w'
                  | (Sum.inr xs, u') =>
                      match tapeSearchPairTable O st xs ys with
                      | some (i, rbits, j, cbits, v) =>
                          tapeLoopTable hT d s t O R C fuel'
                            (st.addBoth (R i) rbits (C j) cbits v)
                            (i :: rowPos) (j :: colPos) u' w'
                      | none => true

/-- Full-matrix tape-driven row search (reads entries directly from `M`). -/
def tapeSearchRowFull {T n' m' : ℕ} (hT : 0 < T)
    (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ) (R : Fin T → Fin (n' + 1))
    (st : SubmatrixState (n' + 1) (m' + 1)) :
    ℕ → ℕ → (Sum (Fin (n' + 1) × List Bool) (List (Fin (n' + 1) × List Bool))) × ℕ
  | u, 0 => (Sum.inr [], u)
  | u, k + 1 =>
      let x := readTape hT R u
      let rbits := rowBitsOf M st.cols x
      if isNewRowBits st rbits then
        (Sum.inl (x, rbits), u + 1)
      else
        match tapeSearchRowFull hT M R st (u + 1) k with
        | (Sum.inl found, u') => (Sum.inl found, u')
        | (Sum.inr rest, u') => (Sum.inr ((x, rbits) :: rest), u')

/-- Zero-trial equation for `tapeSearchRowFull`. -/
theorem tapeSearchRowFull_zero {T n' m' : ℕ} (hT : 0 < T)
    (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ) (R : Fin T → Fin (n' + 1))
    (st : SubmatrixState (n' + 1) (m' + 1)) (u : ℕ) :
    tapeSearchRowFull hT M R st u 0 = (Sum.inr [], u) := by rfl

/-- Successor-trial equation for `tapeSearchRowFull`. -/
theorem tapeSearchRowFull_succ {T n' m' : ℕ} (hT : 0 < T)
    (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ) (R : Fin T → Fin (n' + 1))
    (st : SubmatrixState (n' + 1) (m' + 1)) (u k : ℕ) :
    tapeSearchRowFull hT M R st u (k + 1) =
      let x := readTape hT R u
      let rbits := rowBitsOf M st.cols x
      if isNewRowBits st rbits then
        (Sum.inl (x, rbits), u + 1)
      else
        match tapeSearchRowFull hT M R st (u + 1) k with
        | (Sum.inl found, u') => (Sum.inl found, u')
        | (Sum.inr rest, u') => (Sum.inr ((x, rbits) :: rest), u') := by
  rw [tapeSearchRowFull]
  dsimp only
  split_ifs
  · rfl
  · cases tapeSearchRowFull hT M R st (u + 1) k with
    | mk r u' => cases r <;> rfl

/-- Full-matrix tape-driven column search (reads entries directly from `M`). -/
def tapeSearchColFull {T n' m' : ℕ} (hT : 0 < T)
    (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ) (C : Fin T → Fin (m' + 1))
    (st : SubmatrixState (n' + 1) (m' + 1)) :
    ℕ → ℕ → (Sum (Fin (m' + 1) × List Bool) (List (Fin (m' + 1) × List Bool))) × ℕ
  | w, 0 => (Sum.inr [], w)
  | w, k + 1 =>
      let y := readTape hT C w
      let cbits := colBitsOf M st.rows y
      if isNewColBits st cbits then
        (Sum.inl (y, cbits), w + 1)
      else
        match tapeSearchColFull hT M C st (w + 1) k with
        | (Sum.inl found, w') => (Sum.inl found, w')
        | (Sum.inr rest, w') => (Sum.inr ((y, cbits) :: rest), w')

/-- Zero-trial equation for `tapeSearchColFull`. -/
theorem tapeSearchColFull_zero {T n' m' : ℕ} (hT : 0 < T)
    (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ) (C : Fin T → Fin (m' + 1))
    (st : SubmatrixState (n' + 1) (m' + 1)) (w : ℕ) :
    tapeSearchColFull hT M C st w 0 = (Sum.inr [], w) := by rfl

/-- Successor-trial equation for `tapeSearchColFull`. -/
theorem tapeSearchColFull_succ {T n' m' : ℕ} (hT : 0 < T)
    (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ) (C : Fin T → Fin (m' + 1))
    (st : SubmatrixState (n' + 1) (m' + 1)) (w k : ℕ) :
    tapeSearchColFull hT M C st w (k + 1) =
      let y := readTape hT C w
      let cbits := colBitsOf M st.rows y
      if isNewColBits st cbits then
        (Sum.inl (y, cbits), w + 1)
      else
        match tapeSearchColFull hT M C st (w + 1) k with
        | (Sum.inl found, w') => (Sum.inl found, w')
        | (Sum.inr rest, w') => (Sum.inr ((y, cbits) :: rest), w') := by
  rw [tapeSearchColFull]
  dsimp only
  split_ifs
  · rfl
  · cases tapeSearchColFull hT M C st (w + 1) k with
    | mk r w' => cases r <;> rfl

/-- Full-matrix deterministic pair check (reads corner entries directly from `M`). -/
def tapeSearchPairFull {n' m' : ℕ} (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ)
    (st : SubmatrixState (n' + 1) (m' + 1)) :
    List (Fin (n' + 1) × List Bool) → List (Fin (m' + 1) × List Bool) →
      Option (Fin (n' + 1) × List Bool × Fin (m' + 1) × List Bool × Bool)
  | [], _ => none
  | _, [] => none
  | (x, rbits) :: xs, (y, cbits) :: ys =>
      let v := decide (M x y = 1)
      if isNewPairBits st rbits cbits v then
        some (x, rbits, y, cbits, v)
      else
        tapeSearchPairFull M st xs ys

/-- Empty-left equation for `tapeSearchPairFull`. -/
theorem tapeSearchPairFull_nil_left {n' m' : ℕ} (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ)
    (st : SubmatrixState (n' + 1) (m' + 1)) (ys : List (Fin (m' + 1) × List Bool)) :
    tapeSearchPairFull M st [] ys = none := by rfl

/-- Empty-right equation for `tapeSearchPairFull`. -/
theorem tapeSearchPairFull_nil_right {n' m' : ℕ} (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ)
    (st : SubmatrixState (n' + 1) (m' + 1)) (xs : List (Fin (n' + 1) × List Bool)) :
    tapeSearchPairFull M st xs [] = none := by
  cases xs <;> rfl

/-- Cons equation for `tapeSearchPairFull`. -/
theorem tapeSearchPairFull_cons {n' m' : ℕ} (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ)
    (st : SubmatrixState (n' + 1) (m' + 1)) (x : Fin (n' + 1)) (rbits : List Bool)
    (xs : List (Fin (n' + 1) × List Bool)) (y : Fin (m' + 1)) (cbits : List Bool)
    (ys : List (Fin (m' + 1) × List Bool)) :
    tapeSearchPairFull M st ((x, rbits) :: xs) ((y, cbits) :: ys) =
      let v := decide (M x y = 1)
      if isNewPairBits st rbits cbits v then
        some (x, rbits, y, cbits, v)
      else
        tapeSearchPairFull M st xs ys := by rfl

/-- Full-matrix tape-driven loop (reads entries directly from `M` without consulting `rowPos` or
`colPos`). -/
noncomputable def tapeLoopFull {T n' m' : ℕ} (hT : 0 < T) (d s t : ℕ)
    (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ)
    (R : Fin T → Fin (n' + 1)) (C : Fin T → Fin (m' + 1)) :
    ℕ → SubmatrixState (n' + 1) (m' + 1) → ℕ → ℕ → Bool
  | fuel, st, u, w =>
      if st.rows.length * st.cols.length > binomLe d s * 2 ^ d then
        false
      else if !hasSmallRank st s d then
        false
      else
        match fuel with
        | 0 => false
        | fuel' + 1 =>
            if st.rows.length ≥ st.cols.length then
              match tapeSearchRowFull hT M R st u t with
              | (Sum.inl (x, rbits), u') =>
                  tapeLoopFull hT d s t M R C fuel' (st.addRow x rbits) u' w
              | (Sum.inr xs, u') =>
                  match tapeSearchColFull hT M C st w t with
                  | (Sum.inl (y, cbits), w') =>
                      tapeLoopFull hT d s t M R C fuel' (st.addCol y cbits) u' w'
                  | (Sum.inr ys, w') =>
                      match tapeSearchPairFull M st xs ys with
                      | some (x, rbits, y, cbits, v) =>
                          tapeLoopFull hT d s t M R C fuel' (st.addBoth x rbits y cbits v) u' w'
                      | none => true
            else
              match tapeSearchColFull hT M C st w t with
              | (Sum.inl (y, cbits), w') =>
                  tapeLoopFull hT d s t M R C fuel' (st.addCol y cbits) u w'
              | (Sum.inr ys, w') =>
                  match tapeSearchRowFull hT M R st u t with
                  | (Sum.inl (x, rbits), u') =>
                      tapeLoopFull hT d s t M R C fuel' (st.addRow x rbits) u' w'
                  | (Sum.inr xs, u') =>
                      match tapeSearchPairFull M st xs ys with
                      | some (x, rbits, y, cbits, v) =>
                          tapeLoopFull hT d s t M R C fuel' (st.addBoth x rbits y cbits v) u' w'
                      | none => true

/-- Zero-fuel equation for `tapeLoopFull`. -/
theorem tapeLoopFull_zero {T n' m' : ℕ} (hT : 0 < T) (d s t : ℕ)
    (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ)
    (R : Fin T → Fin (n' + 1)) (C : Fin T → Fin (m' + 1))
    (st : SubmatrixState (n' + 1) (m' + 1)) (u w : ℕ) :
    tapeLoopFull hT d s t M R C 0 st u w = false := by
  rw [tapeLoopFull]
  split_ifs <;> rfl

/-- Successor-fuel equation for `tapeLoopFull`. -/
theorem tapeLoopFull_succ {T n' m' : ℕ} (hT : 0 < T) (d s t : ℕ)
    (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ)
    (R : Fin T → Fin (n' + 1)) (C : Fin T → Fin (m' + 1))
    (fuel' : ℕ) (st : SubmatrixState (n' + 1) (m' + 1)) (u w : ℕ) :
    tapeLoopFull hT d s t M R C (fuel' + 1) st u w =
      if st.rows.length * st.cols.length > binomLe d s * 2 ^ d then
        false
      else if !hasSmallRank st s d then
        false
      else if st.rows.length ≥ st.cols.length then
        match tapeSearchRowFull hT M R st u t with
        | (Sum.inl (x, rbits), u') =>
            tapeLoopFull hT d s t M R C fuel' (st.addRow x rbits) u' w
        | (Sum.inr xs, u') =>
            match tapeSearchColFull hT M C st w t with
            | (Sum.inl (y, cbits), w') =>
                tapeLoopFull hT d s t M R C fuel' (st.addCol y cbits) u' w'
            | (Sum.inr ys, w') =>
                match tapeSearchPairFull M st xs ys with
                | some (x, rbits, y, cbits, v) =>
                    tapeLoopFull hT d s t M R C fuel' (st.addBoth x rbits y cbits v) u' w'
                | none => true
      else
        match tapeSearchColFull hT M C st w t with
        | (Sum.inl (y, cbits), w') =>
            tapeLoopFull hT d s t M R C fuel' (st.addCol y cbits) u w'
        | (Sum.inr ys, w') =>
            match tapeSearchRowFull hT M R st u t with
            | (Sum.inl (x, rbits), u') =>
                tapeLoopFull hT d s t M R C fuel' (st.addRow x rbits) u' w'
            | (Sum.inr xs, u') =>
                match tapeSearchPairFull M st xs ys with
                | some (x, rbits, y, cbits, v) =>
                    tapeLoopFull hT d s t M R C fuel' (st.addBoth x rbits y cbits v) u' w'
                | none => true := by
  rw [tapeLoopFull]
  split_ifs
  · rfl
  · rfl
  · cases tapeSearchRowFull hT M R st u t with
    | mk r u' =>
      cases r with
      | inl found => rfl
      | inr xs =>
        cases tapeSearchColFull hT M C st w t with
        | mk c w' =>
          cases c with
          | inl found => rfl
          | inr ys => cases tapeSearchPairFull M st xs ys <;> rfl
  · cases tapeSearchColFull hT M C st w t with
    | mk c w' =>
      cases c with
      | inl found => rfl
      | inr ys =>
        cases tapeSearchRowFull hT M R st u t with
        | mk r u' =>
          cases r with
          | inl found => rfl
          | inr xs => cases tapeSearchPairFull M st xs ys <;> rfl

/-! ### Deterministic equivalence of hyperbolic table simulation and full-matrix tape execution -/

private theorem tapeSearchRowTable_eq_full {T n' m' : ℕ} (hT : 0 < T)
    {M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ}
    {O : Fin T → Fin T → Bool} {R : Fin T → Fin (n' + 1)} {C : Fin T → Fin (m' + 1)}
    (hO : ∀ i j : Fin T, (i.1 + 1) * (j.1 + 1) ≤ T → O i j = decide (M (R i) (C j) = 1))
    {st : SubmatrixState (n' + 1) (m' + 1)} {colPos : List (Fin T)}
    (hcols : colPos.map C = st.cols) {wCap : ℕ}
    (hcol_lt : ∀ j ∈ colPos, j.1 + 1 ≤ wCap) :
    ∀ (k u : ℕ), u + k ≤ T → (u + k) * wCap ≤ T →
      (tapeSearchRowTable hT O R st colPos u k).2 = (tapeSearchRowFull hT M R st u k).2 ∧
        u ≤ (tapeSearchRowTable hT O R st colPos u k).2 ∧
        (tapeSearchRowTable hT O R st colPos u k).2 ≤ u + k ∧
        match (tapeSearchRowTable hT O R st colPos u k).1,
            (tapeSearchRowFull hT M R st u k).1 with
        | Sum.inl (i, rbits), Sum.inl (x, rbits') =>
            R i = x ∧ rbits = rbits' ∧ i.1 + 1 ≤ (tapeSearchRowTable hT O R st colPos u k).2
        | Sum.inr xs, Sum.inr xs' =>
            xs.map (fun p ↦ (R p.1, p.2)) = xs' ∧
              ∀ p ∈ xs, p.1.1 + 1 ≤ (tapeSearchRowTable hT O R st colPos u k).2
        | _, _ => False := by
  intro k
  induction k with
  | zero =>
      intro u _ _
      simp [tapeSearchRowTable, tapeSearchRowFull]
  | succ k ih =>
      intro u huk hprod
      have huT : u < T := by omega
      have hidx : finTape hT u = ⟨u, huT⟩ := by simp [finTape, huT]
      have hread : readTape hT R u = R ⟨u, huT⟩ := by simp [readTape, huT]
      have hrbits : colPos.map (fun j ↦ O (finTape hT u) j) =
          rowBitsOf M st.cols (readTape hT R u) := by
        rw [hidx, hread, rowBitsOf_eq, ← hcols, List.map_map]
        refine List.map_congr_left fun j hj ↦ ?_
        have hjm : j.1 + 1 ≤ wCap := hcol_lt j hj
        have hmul : (u + 1) * (j.1 + 1) ≤ T := by
          calc (u + 1) * (j.1 + 1) ≤ (u + (k + 1)) * wCap :=
                Nat.mul_le_mul (by omega) hjm
            _ ≤ T := hprod
        exact hO ⟨u, huT⟩ j hmul
      simp only [tapeSearchRowTable, tapeSearchRowFull]
      rw [hrbits]
      split_ifs with hnew
      · refine ⟨rfl, by omega, by omega, ?_⟩
        rw [hidx, hread]
        exact ⟨rfl, rfl, by simp⟩
      · have hih := ih (u + 1) (by omega)
          (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hprod)
        cases hT1 : tapeSearchRowTable hT O R st colPos (u + 1) k with
        | mk rT uT =>
          cases hF1 : tapeSearchRowFull hT M R st (u + 1) k with
          | mk rF uF =>
            rw [hT1, hF1] at hih
            obtain ⟨hu_eq, hu_ge, hu_le, hmatch⟩ := hih
            cases rT with
            | inl foundT =>
              cases rF with
              | inl foundF =>
                refine ⟨hu_eq, by dsimp only; omega, by dsimp only; omega, hmatch⟩
              | inr _ => exact False.elim hmatch
            | inr restT =>
              cases rF with
              | inl _ => exact False.elim hmatch
              | inr restF =>
                refine ⟨hu_eq, by dsimp only; omega, by dsimp only; omega, ?_⟩
                simp only [List.map_cons]
                refine ⟨?_, ?_⟩
                · rw [hidx, hread, hmatch.1]
                · intro p hp
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · rw [hidx]; dsimp only; omega
                  · exact hmatch.2 p hp'

private theorem tapeSearchColTable_eq_full {T n' m' : ℕ} (hT : 0 < T)
    {M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ}
    {O : Fin T → Fin T → Bool} {R : Fin T → Fin (n' + 1)} {C : Fin T → Fin (m' + 1)}
    (hO : ∀ i j : Fin T, (i.1 + 1) * (j.1 + 1) ≤ T → O i j = decide (M (R i) (C j) = 1))
    {st : SubmatrixState (n' + 1) (m' + 1)} {rowPos : List (Fin T)}
    (hrows : rowPos.map R = st.rows) {uCap : ℕ}
    (hrow_lt : ∀ i ∈ rowPos, i.1 + 1 ≤ uCap) :
    ∀ (k w : ℕ), w + k ≤ T → uCap * (w + k) ≤ T →
      (tapeSearchColTable hT O C st rowPos w k).2 = (tapeSearchColFull hT M C st w k).2 ∧
        w ≤ (tapeSearchColTable hT O C st rowPos w k).2 ∧
        (tapeSearchColTable hT O C st rowPos w k).2 ≤ w + k ∧
        match (tapeSearchColTable hT O C st rowPos w k).1,
            (tapeSearchColFull hT M C st w k).1 with
        | Sum.inl (j, cbits), Sum.inl (y, cbits') =>
            C j = y ∧ cbits = cbits' ∧ j.1 + 1 ≤ (tapeSearchColTable hT O C st rowPos w k).2
        | Sum.inr ys, Sum.inr ys' =>
            ys.map (fun q ↦ (C q.1, q.2)) = ys' ∧
              ∀ q ∈ ys, q.1.1 + 1 ≤ (tapeSearchColTable hT O C st rowPos w k).2
        | _, _ => False := by
  intro k
  induction k with
  | zero =>
      intro w _ _
      simp [tapeSearchColTable, tapeSearchColFull]
  | succ k ih =>
      intro w hwk hprod
      have hwT : w < T := by omega
      have hidx : finTape hT w = ⟨w, hwT⟩ := by simp [finTape, hwT]
      have hread : readTape hT C w = C ⟨w, hwT⟩ := by simp [readTape, hwT]
      have hcbits : rowPos.map (fun i ↦ O i (finTape hT w)) =
          colBitsOf M st.rows (readTape hT C w) := by
        rw [hidx, hread, colBitsOf_eq, ← hrows, List.map_map]
        refine List.map_congr_left fun i hi ↦ ?_
        have him : i.1 + 1 ≤ uCap := hrow_lt i hi
        have hmul : (i.1 + 1) * (w + 1) ≤ T := by
          calc (i.1 + 1) * (w + 1) ≤ uCap * (w + (k + 1)) :=
                Nat.mul_le_mul him (by omega)
            _ ≤ T := hprod
        exact hO i ⟨w, hwT⟩ hmul
      simp only [tapeSearchColTable, tapeSearchColFull]
      rw [hcbits]
      split_ifs with hnew
      · refine ⟨rfl, by omega, by omega, ?_⟩
        rw [hidx, hread]
        exact ⟨rfl, rfl, by simp⟩
      · have hih := ih (w + 1) (by omega)
          (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hprod)
        cases hT1 : tapeSearchColTable hT O C st rowPos (w + 1) k with
        | mk rT wT =>
          cases hF1 : tapeSearchColFull hT M C st (w + 1) k with
          | mk rF wF =>
            rw [hT1, hF1] at hih
            obtain ⟨hw_eq, hw_ge, hw_le, hmatch⟩ := hih
            cases rT with
            | inl foundT =>
              cases rF with
              | inl foundF =>
                refine ⟨hw_eq, by dsimp only; omega, by dsimp only; omega, hmatch⟩
              | inr _ => exact False.elim hmatch
            | inr restT =>
              cases rF with
              | inl _ => exact False.elim hmatch
              | inr restF =>
                refine ⟨hw_eq, by dsimp only; omega, by dsimp only; omega, ?_⟩
                simp only [List.map_cons]
                refine ⟨?_, ?_⟩
                · rw [hidx, hread, hmatch.1]
                · intro q hq
                  rcases List.mem_cons.mp hq with rfl | hq'
                  · rw [hidx]; dsimp only; omega
                  · exact hmatch.2 q hq'

private theorem tapeSearchPairTable_eq_full {T n' m' : ℕ}
    {M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ}
    {O : Fin T → Fin T → Bool} {R : Fin T → Fin (n' + 1)} {C : Fin T → Fin (m' + 1)}
    (hO : ∀ i j : Fin T, (i.1 + 1) * (j.1 + 1) ≤ T → O i j = decide (M (R i) (C j) = 1))
    (st : SubmatrixState (n' + 1) (m' + 1)) {uCap wCap : ℕ} (hprod : uCap * wCap ≤ T) :
    ∀ (xs : List (Fin T × List Bool)) (ys : List (Fin T × List Bool)),
      (∀ p ∈ xs, p.1.1 + 1 ≤ uCap) → (∀ q ∈ ys, q.1.1 + 1 ≤ wCap) →
      match tapeSearchPairTable O st xs ys,
          tapeSearchPairFull M st (xs.map fun p ↦ (R p.1, p.2))
            (ys.map fun q ↦ (C q.1, q.2)) with
      | none, none => True
      | some (i, rbits, j, cbits, v), some (x, rbits', y, cbits', v') =>
          R i = x ∧ rbits = rbits' ∧ C j = y ∧ cbits = cbits' ∧ v = v' ∧
            i.1 + 1 ≤ uCap ∧ j.1 + 1 ≤ wCap
      | _, _ => False := by
  intro xs
  induction xs with
  | nil => intro ys _ _; simp [tapeSearchPairTable, tapeSearchPairFull]
  | cons p xs ih =>
      intro ys hxs hys
      cases ys with
      | nil => simp [tapeSearchPairTable, tapeSearchPairFull]
      | cons q ys =>
          rcases p with ⟨i, rbits⟩
          rcases q with ⟨j, cbits⟩
          have hi : i.1 + 1 ≤ uCap := hxs (i, rbits) (by simp)
          have hj : j.1 + 1 ≤ wCap := hys (j, cbits) (by simp)
          have hOij : O i j = decide (M (R i) (C j) = 1) :=
            hO i j ((Nat.mul_le_mul hi hj).trans hprod)
          simp only [List.map_cons, tapeSearchPairTable, tapeSearchPairFull]
          rw [hOij]
          split_ifs with hnew
          · exact ⟨rfl, rfl, rfl, rfl, rfl, hi, hj⟩
          · exact ih ys (fun p' hp' ↦ hxs p' (List.mem_cons_of_mem _ hp'))
              (fun q' hq' ↦ hys q' (List.mem_cons_of_mem _ hq'))

/-- **Lemma `\ref{TDR}` + Table Adequacy (`main.tex:498-570`)**: whenever `t ≥ 2`,
`T = 4 * \binom{d}{\le s} * 2^d * t^2`, and `O` agrees with `M` on `hyperbolicPairs T`, the
hyperbolic table simulation `tapeLoopTable` produces the exact same Boolean output as the
full-matrix tape execution `tapeLoopFull`. -/
theorem tapeLoopTable_eq_full {n' m' d s t : ℕ} (ht : 2 ≤ t)
    {M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ}
    {O : Fin (4 * (binomLe d s * 2 ^ d) * t ^ 2) →
      Fin (4 * (binomLe d s * 2 ^ d) * t ^ 2) → Bool}
    {R : Fin (4 * (binomLe d s * 2 ^ d) * t ^ 2) → Fin (n' + 1)}
    {C : Fin (4 * (binomLe d s * 2 ^ d) * t ^ 2) → Fin (m' + 1)}
    (hO : ∀ i j : Fin (4 * (binomLe d s * 2 ^ d) * t ^ 2),
      (i.1 + 1) * (j.1 + 1) ≤ 4 * (binomLe d s * 2 ^ d) * t ^ 2 →
      O i j = decide (M (R i) (C j) = 1)) :
    ∀ (fuel : ℕ) (st : SubmatrixState (n' + 1) (m' + 1))
      (rowPos colPos : List (Fin (4 * (binomLe d s * 2 ^ d) * t ^ 2))) (u w : ℕ),
      1 ≤ st.rows.length → 1 ≤ st.cols.length →
      rowPos.map R = st.rows → colPos.map C = st.cols →
      (∀ i ∈ rowPos, i.1 + 1 ≤ u) → (∀ j ∈ colPos, j.1 + 1 ≤ w) →
      u ≤ rowTapeUpper t st.rows.length st.cols.length →
      w ≤ colTapeUpper t st.rows.length st.cols.length →
      tapeLoopTable (by have := binomLe_mul_two_pow_pos d s; positivity) d s t O R C
        fuel st rowPos colPos u w =
      tapeLoopFull (by have := binomLe_mul_two_pow_pos d s; positivity) d s t M R C
        fuel st u w := by
  let B := binomLe d s * 2 ^ d
  let T := 4 * B * t ^ 2
  have hB : 1 ≤ B := binomLe_mul_two_pow_pos d s
  have hT : 0 < T := by positivity
  intro fuel
  induction fuel with
  | zero =>
      intro st rowPos colPos u w _ _ _ _ _ _ _ _
      simp [tapeLoopTable, tapeLoopFull]
  | succ fuel' ih =>
      intro st rowPos colPos u w ha hb hrows hcols hrow_lt hcol_lt hu_le hw_le
      simp only [tapeLoopTable, tapeLoopFull]
      split_ifs with hgt hsmall hge
      · rfl
      · rfl
      · have hab : st.rows.length * st.cols.length ≤ B := Nat.le_of_not_lt hgt
        have hstep := hyperbolic_step_bound ht ha hb hab
        have htrans := (tapeUpper_transitions (t := t) ha hb).1 hge
        have hboth := (tapeUpper_transitions (t := t) ha hb).2.2
        have hut_le_T : u + t ≤ T := by
          have : 1 ≤ colTapeUpper t st.rows.length st.cols.length + t := by omega
          calc u + t ≤ (rowTapeUpper t st.rows.length st.cols.length + t) * 1 := by omega
            _ ≤ (rowTapeUpper t st.rows.length st.cols.length + t) *
                  (colTapeUpper t st.rows.length st.cols.length + t) := Nat.mul_le_mul_left _ this
            _ ≤ T := hstep
        have hwt_le_T : w + t ≤ T := by
          have : 1 ≤ rowTapeUpper t st.rows.length st.cols.length + t := by omega
          calc w + t ≤ 1 * (colTapeUpper t st.rows.length st.cols.length + t) := by omega
            _ ≤ (rowTapeUpper t st.rows.length st.cols.length + t) *
                  (colTapeUpper t st.rows.length st.cols.length + t) := Nat.mul_le_mul_right _ this
            _ ≤ T := hstep
        have hprod_r : (u + t) * w ≤ T :=
          (Nat.mul_le_mul (by omega) (by omega)).trans hstep
        have hsr := tapeSearchRowTable_eq_full hT hO hcols hcol_lt t u hut_le_T hprod_r
        cases hTr : tapeSearchRowTable hT O R st colPos u t with
        | mk rT uT =>
          cases hFr : tapeSearchRowFull hT M R st u t with
          | mk rF uF =>
            rw [hTr, hFr] at hsr
            obtain ⟨hu_eq, hu_ge, hu_ub, hrmatch⟩ := hsr
            subst hu_eq
            cases rT with
            | inl foundT =>
              cases rF with
              | inl foundF =>
                rcases foundT with ⟨i, rbits⟩
                rcases foundF with ⟨x, rbits'⟩
                obtain ⟨rfl, rfl, hi_le⟩ := hrmatch
                refine ih (st.addRow (R i) rbits) (i :: rowPos) colPos uT w
                  (by simp) (by simpa) (by simp [hrows]) (by simpa using hcols)
                  (fun i' hi' ↦ by
                    rcases List.mem_cons.mp hi' with rfl | hi''
                    · exact hi_le
                    · exact (hrow_lt i' hi'').trans hu_ge)
                  hcol_lt
                  (by simp only [SubmatrixState.addRow_rows, SubmatrixState.addRow_cols,
                    List.length_cons]; exact (hu_ub.trans (by omega)).trans htrans.1)
                  (by simp only [SubmatrixState.addRow_rows, SubmatrixState.addRow_cols,
                    List.length_cons]; exact hw_le.trans htrans.2.1)
              | inr _ => exact False.elim hrmatch
            | inr xsT =>
              cases rF with
              | inl _ => exact False.elim hrmatch
              | inr xsF =>
                obtain ⟨hxs_map, hxs_lt⟩ := hrmatch
                have hprod_c : u * (w + t) ≤ T :=
                  (Nat.mul_le_mul (by omega) (by omega)).trans hstep
                have hsc := tapeSearchColTable_eq_full hT hO hrows hrow_lt t w hwt_le_T hprod_c
                cases hTc : tapeSearchColTable hT O C st rowPos w t with
                | mk cT wT =>
                  cases hFc : tapeSearchColFull hT M C st w t with
                  | mk cF wF =>
                    rw [hTc, hFc] at hsc
                    obtain ⟨hw_eq, hw_ge, hw_ub, hcmatch⟩ := hsc
                    subst hw_eq
                    cases cT with
                    | inl foundT =>
                      cases cF with
                      | inl foundF =>
                        rcases foundT with ⟨j, cbits⟩
                        rcases foundF with ⟨y, cbits'⟩
                        obtain ⟨rfl, rfl, hj_le⟩ := hcmatch
                        refine ih (st.addCol (C j) cbits) rowPos (j :: colPos) uT wT
                          (by simpa) (by simp) (by simpa using hrows) (by simp [hcols])
                          (fun i' hi' ↦ (hrow_lt i' hi').trans hu_ge)
                          (fun j' hj' ↦ by
                            rcases List.mem_cons.mp hj' with rfl | hj''
                            · exact hj_le
                            · exact (hcol_lt j' hj'').trans hw_ge)
                          (by simp only [SubmatrixState.addCol_rows, SubmatrixState.addCol_cols,
                            List.length_cons]; exact (hu_ub.trans (by omega)).trans htrans.2.2.1)
                          (by simp only [SubmatrixState.addCol_rows, SubmatrixState.addCol_cols,
                            List.length_cons]; exact (hw_ub.trans (by omega)).trans htrans.2.2.2)
                      | inr _ => exact False.elim hcmatch
                    | inr ysT =>
                      cases cF with
                      | inl _ => exact False.elim hcmatch
                      | inr ysF =>
                        obtain ⟨hys_map, hys_lt⟩ := hcmatch
                        have hprod_p : uT * wT ≤ T :=
                          (Nat.mul_le_mul (by omega) (by omega)).trans hstep
                        have hsp := tapeSearchPairTable_eq_full hO st hprod_p xsT ysT hxs_lt hys_lt
                        rw [hxs_map, hys_map] at hsp
                        dsimp only
                        cases hTp : tapeSearchPairTable O st xsT ysT with
                        | none =>
                          cases hFp : tapeSearchPairFull M st xsF ysF with
                          | none => rfl
                          | some _ => rw [hTp, hFp] at hsp; exact False.elim hsp
                        | some pT =>
                          cases hFp : tapeSearchPairFull M st xsF ysF with
                          | none => rw [hTp, hFp] at hsp; exact False.elim hsp
                          | some pF =>
                            rw [hTp, hFp] at hsp
                            rcases pT with ⟨i, rbits, j, cbits, v⟩
                            rcases pF with ⟨x, rbits', y, cbits', v'⟩
                            obtain ⟨rfl, rfl, rfl, rfl, rfl, hi_le, hj_le⟩ := hsp
                            refine ih (st.addBoth (R i) rbits (C j) cbits v)
                              (i :: rowPos) (j :: colPos) uT wT
                              (by simp) (by simp) (by simp [hrows]) (by simp [hcols])
                              (fun i' hi' ↦ by
                                rcases List.mem_cons.mp hi' with rfl | hi''
                                · exact hi_le
                                · exact (hrow_lt i' hi'').trans hu_ge)
                              (fun j' hj' ↦ by
                                rcases List.mem_cons.mp hj' with rfl | hj''
                                · exact hj_le
                                · exact (hcol_lt j' hj'').trans hw_ge)
                              (by
                                simp only [SubmatrixState.addBoth_rows,
                                  SubmatrixState.addBoth_cols, List.length_cons]
                                exact (hu_ub.trans (by omega)).trans hboth.1)
                              (by
                                simp only [SubmatrixState.addBoth_rows,
                                  SubmatrixState.addBoth_cols, List.length_cons]
                                exact (hw_ub.trans (by omega)).trans hboth.2)
      · have hab : st.rows.length * st.cols.length ≤ B := Nat.le_of_not_lt hgt
        have hlt : st.rows.length < st.cols.length := Nat.lt_of_not_ge hge
        have hstep := hyperbolic_step_bound ht ha hb hab
        have htrans := (tapeUpper_transitions (t := t) ha hb).2.1 hlt
        have hboth := (tapeUpper_transitions (t := t) ha hb).2.2
        have hut_le_T : u + t ≤ T := by
          have : 1 ≤ colTapeUpper t st.rows.length st.cols.length + t := by omega
          calc u + t ≤ (rowTapeUpper t st.rows.length st.cols.length + t) * 1 := by omega
            _ ≤ (rowTapeUpper t st.rows.length st.cols.length + t) *
                  (colTapeUpper t st.rows.length st.cols.length + t) := Nat.mul_le_mul_left _ this
            _ ≤ T := hstep
        have hwt_le_T : w + t ≤ T := by
          have : 1 ≤ rowTapeUpper t st.rows.length st.cols.length + t := by omega
          calc w + t ≤ 1 * (colTapeUpper t st.rows.length st.cols.length + t) := by omega
            _ ≤ (rowTapeUpper t st.rows.length st.cols.length + t) *
                  (colTapeUpper t st.rows.length st.cols.length + t) := Nat.mul_le_mul_right _ this
            _ ≤ T := hstep
        have hprod_c : u * (w + t) ≤ T :=
          (Nat.mul_le_mul (by omega) (by omega)).trans hstep
        have hsc := tapeSearchColTable_eq_full hT hO hrows hrow_lt t w hwt_le_T hprod_c
        cases hTc : tapeSearchColTable hT O C st rowPos w t with
        | mk cT wT =>
          cases hFc : tapeSearchColFull hT M C st w t with
          | mk cF wF =>
            rw [hTc, hFc] at hsc
            obtain ⟨hw_eq, hw_ge, hw_ub, hcmatch⟩ := hsc
            subst hw_eq
            cases cT with
            | inl foundT =>
              cases cF with
              | inl foundF =>
                rcases foundT with ⟨j, cbits⟩
                rcases foundF with ⟨y, cbits'⟩
                obtain ⟨rfl, rfl, hj_le⟩ := hcmatch
                refine ih (st.addCol (C j) cbits) rowPos (j :: colPos) u wT
                  (by simpa) (by simp) (by simpa using hrows) (by simp [hcols])
                  hrow_lt
                  (fun j' hj' ↦ by
                    rcases List.mem_cons.mp hj' with rfl | hj''
                    · exact hj_le
                    · exact (hcol_lt j' hj'').trans hw_ge)
                  (by simp only [SubmatrixState.addCol_rows, SubmatrixState.addCol_cols,
                    List.length_cons]; exact hu_le.trans htrans.1)
                  (by simp only [SubmatrixState.addCol_rows, SubmatrixState.addCol_cols,
                    List.length_cons]; exact (hw_ub.trans (by omega)).trans htrans.2.1)
              | inr _ => exact False.elim hcmatch
            | inr ysT =>
              cases cF with
              | inl _ => exact False.elim hcmatch
              | inr ysF =>
                obtain ⟨hys_map, hys_lt⟩ := hcmatch
                have hprod_r : (u + t) * w ≤ T :=
                  (Nat.mul_le_mul (by omega) (by omega)).trans hstep
                have hsr := tapeSearchRowTable_eq_full hT hO hcols hcol_lt t u hut_le_T hprod_r
                cases hTr : tapeSearchRowTable hT O R st colPos u t with
                | mk rT uT =>
                  cases hFr : tapeSearchRowFull hT M R st u t with
                  | mk rF uF =>
                    rw [hTr, hFr] at hsr
                    obtain ⟨hu_eq, hu_ge, hu_ub, hrmatch⟩ := hsr
                    subst hu_eq
                    cases rT with
                    | inl foundT =>
                      cases rF with
                      | inl foundF =>
                        rcases foundT with ⟨i, rbits⟩
                        rcases foundF with ⟨x, rbits'⟩
                        obtain ⟨rfl, rfl, hi_le⟩ := hrmatch
                        refine ih (st.addRow (R i) rbits) (i :: rowPos) colPos uT wT
                          (by simp) (by simpa) (by simp [hrows]) (by simpa using hcols)
                          (fun i' hi' ↦ by
                            rcases List.mem_cons.mp hi' with rfl | hi''
                            · exact hi_le
                            · exact (hrow_lt i' hi'').trans hu_ge)
                          (fun j' hj' ↦ (hcol_lt j' hj').trans hw_ge)
                          (by simp only [SubmatrixState.addRow_rows, SubmatrixState.addRow_cols,
                            List.length_cons]; exact (hu_ub.trans (by omega)).trans htrans.2.2.1)
                          (by simp only [SubmatrixState.addRow_rows, SubmatrixState.addRow_cols,
                            List.length_cons]; exact (hw_ub.trans (by omega)).trans htrans.2.2.2)
                      | inr _ => exact False.elim hrmatch
                    | inr xsT =>
                      cases rF with
                      | inl _ => exact False.elim hrmatch
                      | inr xsF =>
                        obtain ⟨hxs_map, hxs_lt⟩ := hrmatch
                        have hprod_p : uT * wT ≤ T :=
                          (Nat.mul_le_mul (by omega) (by omega)).trans hstep
                        have hsp := tapeSearchPairTable_eq_full hO st hprod_p xsT ysT hxs_lt hys_lt
                        rw [hxs_map, hys_map] at hsp
                        dsimp only
                        cases hTp : tapeSearchPairTable O st xsT ysT with
                        | none =>
                          cases hFp : tapeSearchPairFull M st xsF ysF with
                          | none => rfl
                          | some _ => rw [hTp, hFp] at hsp; exact False.elim hsp
                        | some pT =>
                          cases hFp : tapeSearchPairFull M st xsF ysF with
                          | none => rw [hTp, hFp] at hsp; exact False.elim hsp
                          | some pF =>
                            rw [hTp, hFp] at hsp
                            rcases pT with ⟨i, rbits, j, cbits, v⟩
                            rcases pF with ⟨x, rbits', y, cbits', v'⟩
                            obtain ⟨rfl, rfl, rfl, rfl, rfl, hi_le, hj_le⟩ := hsp
                            refine ih (st.addBoth (R i) rbits (C j) cbits v)
                              (i :: rowPos) (j :: colPos) uT wT
                              (by simp) (by simp) (by simp [hrows]) (by simp [hcols])
                              (fun i' hi' ↦ by
                                rcases List.mem_cons.mp hi' with rfl | hi''
                                · exact hi_le
                                · exact (hrow_lt i' hi'').trans hu_ge)
                              (fun j' hj' ↦ by
                                rcases List.mem_cons.mp hj' with rfl | hj''
                                · exact hj_le
                                · exact (hcol_lt j' hj'').trans hw_ge)
                              (by
                                simp only [SubmatrixState.addBoth_rows,
                                  SubmatrixState.addBoth_cols, List.length_cons]
                                exact (hu_ub.trans (by omega)).trans hboth.1)
                              (by
                                simp only [SubmatrixState.addBoth_rows,
                                  SubmatrixState.addBoth_cols, List.length_cons]
                                exact (hw_ub.trans (by omega)).trans hboth.2)

/-! ### Suffix-independence (congruence) of full-matrix tape execution -/

/-- `tapeSearchRowFull` depends only on tape indices `≥ u`, and leaves the cursor in `[u, u+k]`. -/
theorem tapeSearchRowFull_congr {T n' m' : ℕ} (hT : 0 < T)
    (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ) (st : SubmatrixState (n' + 1) (m' + 1)) :
    ∀ (k u : ℕ) (R₁ R₂ : Fin T → Fin (n' + 1)), u + k ≤ T →
      (∀ i : Fin T, u ≤ i.1 → R₁ i = R₂ i) →
      tapeSearchRowFull hT M R₁ st u k = tapeSearchRowFull hT M R₂ st u k ∧
        u ≤ (tapeSearchRowFull hT M R₁ st u k).2 ∧
        (tapeSearchRowFull hT M R₁ st u k).2 ≤ u + k := by
  intro k
  induction k with
  | zero =>
      intro u R₁ R₂ _ _
      simp [tapeSearchRowFull]
  | succ k ih =>
      intro u R₁ R₂ huk hagree
      have huT : u < T := by omega
      have hread : readTape hT R₁ u = readTape hT R₂ u := by
        simp only [readTape, huT, dite_true]
        exact hagree ⟨u, huT⟩ le_rfl
      simp only [tapeSearchRowFull, hread]
      split_ifs with hnew
      · exact ⟨rfl, by omega, by omega⟩
      · have hih := ih (u + 1) R₁ R₂ (by omega) fun i hi ↦ hagree i (by omega)
        rw [hih.1]
        cases hres : tapeSearchRowFull hT M R₂ st (u + 1) k with
        | mk r u' =>
          have hge : u + 1 ≤ u' := by rw [hih.1, hres] at hih; exact hih.2.1
          have hle : u' ≤ u + 1 + k := by rw [hih.1, hres] at hih; exact hih.2.2
          cases r <;> (dsimp only; exact ⟨rfl, by omega, by omega⟩)

/-- `tapeSearchColFull` depends only on tape indices `≥ w`, and leaves the cursor in `[w, w+k]`. -/
theorem tapeSearchColFull_congr {T n' m' : ℕ} (hT : 0 < T)
    (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ) (st : SubmatrixState (n' + 1) (m' + 1)) :
    ∀ (k w : ℕ) (C₁ C₂ : Fin T → Fin (m' + 1)), w + k ≤ T →
      (∀ j : Fin T, w ≤ j.1 → C₁ j = C₂ j) →
      tapeSearchColFull hT M C₁ st w k = tapeSearchColFull hT M C₂ st w k ∧
        w ≤ (tapeSearchColFull hT M C₁ st w k).2 ∧
        (tapeSearchColFull hT M C₁ st w k).2 ≤ w + k := by
  intro k
  induction k with
  | zero =>
      intro w C₁ C₂ _ _
      simp [tapeSearchColFull]
  | succ k ih =>
      intro w C₁ C₂ hwk hagree
      have hwT : w < T := by omega
      have hread : readTape hT C₁ w = readTape hT C₂ w := by
        simp only [readTape, hwT, dite_true]
        exact hagree ⟨w, hwT⟩ le_rfl
      simp only [tapeSearchColFull, hread]
      split_ifs with hnew
      · exact ⟨rfl, by omega, by omega⟩
      · have hih := ih (w + 1) C₁ C₂ (by omega) fun j hj ↦ hagree j (by omega)
        rw [hih.1]
        cases hres : tapeSearchColFull hT M C₂ st (w + 1) k with
        | mk r w' =>
          have hge : w + 1 ≤ w' := by rw [hih.1, hres] at hih; exact hih.2.1
          have hle : w' ≤ w + 1 + k := by rw [hih.1, hres] at hih; exact hih.2.2
          cases r <;> (dsimp only; exact ⟨rfl, by omega, by omega⟩)

/-- `tapeLoopFull` depends only on row tape indices `≥ u` and column tape indices `≥ w`. -/
theorem tapeLoopFull_congr {T n' m' : ℕ} (hT : 0 < T) (d s t : ℕ)
    (M : Matrix (Fin (n' + 1)) (Fin (m' + 1)) ℕ) :
    ∀ (fuel : ℕ) (st : SubmatrixState (n' + 1) (m' + 1)) (u w : ℕ)
      (R₁ R₂ : Fin T → Fin (n' + 1)) (C₁ C₂ : Fin T → Fin (m' + 1)),
      u + fuel * t ≤ T → w + fuel * t ≤ T →
      (∀ i : Fin T, u ≤ i.1 → R₁ i = R₂ i) →
      (∀ j : Fin T, w ≤ j.1 → C₁ j = C₂ j) →
      tapeLoopFull hT d s t M R₁ C₁ fuel st u w =
        tapeLoopFull hT d s t M R₂ C₂ fuel st u w := by
  intro fuel
  induction fuel with
  | zero =>
      intro st u w R₁ R₂ C₁ C₂ _ _ _ _
      simp [tapeLoopFull]
  | succ fuel' ih =>
      intro st u w R₁ R₂ C₁ C₂ hu hw hR hC
      have hu_t : u + t ≤ T := by nlinarith
      have hw_t : w + t ≤ T := by nlinarith
      have hsr := tapeSearchRowFull_congr hT M st t u R₁ R₂ hu_t hR
      have hsc := tapeSearchColFull_congr hT M st t w C₁ C₂ hw_t hC
      simp only [tapeLoopFull]
      split_ifs with hgt hsmall hge
      · rfl
      · rfl
      · rw [hsr.1]
        cases hr : tapeSearchRowFull hT M R₂ st u t with
        | mk r u' =>
          have hu'_ge : u ≤ u' := by rw [hsr.1, hr] at hsr; exact hsr.2.1
          have hu'_le : u' ≤ u + t := by rw [hsr.1, hr] at hsr; exact hsr.2.2
          cases r with
          | inl found =>
              exact ih _ u' w R₁ R₂ C₁ C₂ (by nlinarith) (by nlinarith)
                (fun i hi ↦ hR i (by omega)) hC
          | inr xs =>
              rw [hsc.1]
              cases hc : tapeSearchColFull hT M C₂ st w t with
              | mk c w' =>
                have hw'_ge : w ≤ w' := by rw [hsc.1, hc] at hsc; exact hsc.2.1
                have hw'_le : w' ≤ w + t := by rw [hsc.1, hc] at hsc; exact hsc.2.2
                cases c with
                | inl found =>
                    exact ih _ u' w' R₁ R₂ C₁ C₂ (by nlinarith) (by nlinarith)
                      (fun i hi ↦ hR i (by omega)) (fun j hj ↦ hC j (by omega))
                | inr ys =>
                    dsimp only
                    cases tapeSearchPairFull M st xs ys with
                    | none => rfl
                    | some p =>
                        exact ih _ u' w' R₁ R₂ C₁ C₂ (by nlinarith) (by nlinarith)
                          (fun i hi ↦ hR i (by omega)) (fun j hj ↦ hC j (by omega))
      · rw [hsc.1]
        cases hc : tapeSearchColFull hT M C₂ st w t with
        | mk c w' =>
          have hw'_ge : w ≤ w' := by rw [hsc.1, hc] at hsc; exact hsc.2.1
          have hw'_le : w' ≤ w + t := by rw [hsc.1, hc] at hsc; exact hsc.2.2
          cases c with
          | inl found =>
              exact ih _ u w' R₁ R₂ C₁ C₂ (by nlinarith) (by nlinarith)
                hR (fun j hj ↦ hC j (by omega))
          | inr ys =>
              rw [hsr.1]
              cases hr : tapeSearchRowFull hT M R₂ st u t with
              | mk r u' =>
                have hu'_ge : u ≤ u' := by rw [hsr.1, hr] at hsr; exact hsr.2.1
                have hu'_le : u' ≤ u + t := by rw [hsr.1, hr] at hsr; exact hsr.2.2
                cases r with
                | inl found =>
                    exact ih _ u' w' R₁ R₂ C₁ C₂ (by nlinarith) (by nlinarith)
                      (fun i hi ↦ hR i (by omega)) (fun j hj ↦ hC j (by omega))
                | inr xs =>
                    dsimp only
                    cases tapeSearchPairFull M st xs ys with
                    | none => rfl
                    | some p =>
                        exact ih _ u' w' R₁ R₂ C₁ C₂ (by nlinarith) (by nlinarith)
                          (fun i hi ↦ hR i (by omega)) (fun j hj ↦ hC j (by omega))

end Papers.arxiv_2301_04406
