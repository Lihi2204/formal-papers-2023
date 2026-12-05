module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Girish Balakrishnan, Sankardeep
   Chakraborty, Seungbum Jo, N S Narayanaswamy, Kunihiko Sadakane, "Succinct Data Structure for
   Graphs with $d$-Dimensional $t$-Representation", arXiv:2311.02427,
   https://arxiv.org/abs/2311.02427. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02427.BoxicityBound
public import Papers.arxiv_2311_02427.SuccinctQueries
public import Papers.arxiv_2311_02427.SuccinctSpace

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Corollary 12: Data Structures for Bounded-Edge and Bounded-Degree Graphs

This module formalizes Corollary 12 (`main.tex:453-461`) combining `BoxicityBound`, `SuccinctSpace`,
and `SuccinctQueries`:

1. **Part 1 — Bounded-edge graphs (`cor_bounded_edges_intRep`, `cor_bounded_edges_space`,
   `cor_bounded_edges_adj`)**: combining Esperet's boxicity bound (`exists_hasDBoxRep_sqrt_m_log_m`,
   `d = boxicityBound m = O(√(m log m))`, `t = 1`) with Theorem 3 gives an
   `O(n √(m log m) log n)`-bit Word-RAM data structure answering `adj(u, v)` in
   `O(√(m log m))` instructions.
2. **Part 2 via Griggs–West (`cor_bounded_degree_intRep`, `cor_bounded_degree_odd_space`,
   `cor_bounded_degree_even_delta_gap`)**: combining Griggs–West's interval number bound
   (`exists_hasTIntervalRep_maxDegree`, `t = (Δ + 2) / 2`, `d = 1`) with Theorem 3 gives
   `n Δ log₂ n + o(n Δ log₂ n)` bits with `O(Δ)` `adj` and `O(Δ² (f(n) + log log Δ) (deg u + 1))`
   `neighbor` whenever `Δ` is odd and `log₂ Δ = o(log₂ n)`. For even `Δ ≥ 2`, `(2t - 1) = Δ + 1`
   exceeds `Δ` by `1` (`cor_bounded_degree_even_delta_gap`).
3. **Part 2 complete resolution for ALL `Δ ≥ 1` (`AdjListAt`, `adjListAdjCode_exec`,
   `adjListNeighborCode_exec`, `cor_bounded_degree_all_delta_space`)**: a direct fixed-stride
   bit-packed Word-RAM adjacency-list structure achieving `n Δ log₂ n + o(n Δ log₂ n)` bits for
   every `Δ ≥ 1` (even or odd, with no growth restriction on `Δ`), with `O(Δ)` `adj` and
   `O(deg u + 1)` `neighbor`.

## Main definitions

* `Papers.arxiv_2311_02427.AdjListAt`, `AdjListFits`, `packAdjListMem`, `adjListWords`:
  bit-packed fixed-stride Word-RAM adjacency-list layout.
* `Papers.arxiv_2311_02427.adjListAdjCode`, `adjListNeighborCode`: fixed Word-RAM programs for
  `adj(u, v)` (`O(Δ)`) and `neighbor(u)` (`O(deg u + 1)`).

## Main results

* `Papers.arxiv_2311_02427.cor_bounded_edges_intRep`, `cor_bounded_edges_space`,
  `cor_bounded_edges_adj`: Corollary 12 Part 1.
* `Papers.arxiv_2311_02427.cor_bounded_degree_intRep`, `cor_bounded_degree_odd_space`,
  `cor_bounded_degree_even_delta_gap`: Corollary 12 Part 2 via Griggs–West and even-`Δ` gap witness.
* `Papers.arxiv_2311_02427.adjListAdjCode_exec`, `adjListNeighborCode_exec`,
  `cor_bounded_degree_all_delta_space`: Corollary 12 Part 2 for all `Δ ≥ 1`.
-/

public section

namespace Papers.arxiv_2311_02427

open Asymptotics Filter Cslib.WordRAM

private def clNoop {r : ℕ} (reg : Fin r) : Code .standard r := .op (.copy reg reg)

private lemma execWithin_clNoop {r w : ℕ} {reg : Fin r} {x : Data r} :
    ExecWithin w (clNoop reg) x x 1 := by
  have h : x.set reg (x.regs reg) = x := by
    cases x; simp [Data.set, Function.update_eq_self]
  simpa [clNoop, h] using
    (ExecWithin.copy (B := .standard) (w := w) (d := reg) (s := reg) (x := x))

private lemma extend_lt {m k K : ℕ} {f : Fin m → Fin k} (hf : ∀ i, K ≤ (f i).val)
    (w1 : Data m) (u : Data k) (r : Fin k) (hr : r.val < K) :
    (w1.extend f u).regs r = u.regs r := by
  dsimp [Data.extend]
  rw [Function.extend_apply']
  rintro ⟨i, hi⟩
  have := hf i; rw [hi] at this; omega

/-! ### Corollary 12 Part 1: Bounded-Edge Graphs (`main.tex:458`) -/

/-- Every finite graph `G` on `Fin n` with `m` edges is isomorphic to the graph of a normalized
axis-1-separated integer box representation `R : IntTDRep n 1 (boxicityBound m)` with
`boxicityBound m = O(√(m log m))`. -/
theorem cor_bounded_edges_intRep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ R : IntTDRep n 1 (boxicityBound G.edgeFinset.card),
      Nonempty (G ≃g R.toGraph) ∧
      R.IsAxis1Separated (one_le_boxicityBound G.edgeFinset.card) := by
  have hbox : HasTDRep G 1 (boxicityBound G.edgeFinset.card) :=
    hasDBoxRep_iff.mp (exists_hasDBoxRep_sqrt_m_log_m G)
  rcases exists_intTDRep_of_hasTDRep le_rfl (one_le_boxicityBound G.edgeFinset.card) hbox with
    ⟨R, hiso, hsep⟩
  exact ⟨R, hiso, hsep (Or.inr rfl)⟩

/-- **Corollary 12 Part 1 (`main.tex:458`) — Space**:
Combining `boxicityBound (m n) = O(√(m n * log (m n)))` (`t = 1`) with Theorem 3 gives a Word-RAM
data structure occupying `(2 * boxicityBound (m n) - 1) * n * log₂ n + o(boxicityBound (m n) *
n * log₂ n)` bits — in particular `≤ 3 * boxicityBound (m n) * n * log₂ n = O(n √(m log m) log n)`
bits eventually. -/
theorem cor_bounded_edges_space {m f w : ℕ → ℕ} {Cw : ℕ}
    (hf_top : Tendsto f atTop atTop)
    (hw1 : ∀ n, 1 ≤ w n) (hwU : ∀ n, w n ≤ Cw * (Nat.log 2 n + 1))
    (R : ∀ n, IntTDRep n 1 (boxicityBound (m n))) :
    ((fun n : ℕ ↦
        ((w n * succinctGraphWords (w n) (f n) (R n) : ℕ) : ℝ) -
        (2 * (boxicityBound (m n) : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ)) =o[atTop]
      (fun n : ℕ ↦ (boxicityBound (m n) : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ))) ∧
    (∀ᶠ n in atTop,
      ((w n * succinctGraphWords (w n) (f n) (R n) : ℕ) : ℝ) ≤
        3 * (boxicityBound (m n) : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
  have h := thm_tdintervalub_space_isLittleO (t := fun _ ↦ 1) (d := fun n ↦ boxicityBound (m n))
    (Ct := 0) (fun _ ↦ le_rfl) (fun n ↦ one_le_boxicityBound (m n)) hf_top
    (Filter.Eventually.of_forall fun _ ↦ by norm_num) hw1 hwU R
  have hmain : (fun n : ℕ ↦
      ((w n * succinctGraphWords (w n) (f n) (R n) : ℕ) : ℝ) -
      (2 * (boxicityBound (m n) : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ)) =o[atTop]
    (fun n : ℕ ↦ (boxicityBound (m n) : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)) := by
    simpa [Nat.cast_one, mul_one, Real.logb_one] using h
  refine ⟨hmain, ?_⟩
  have hbd := (isLittleO_iff.mp hmain) (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hbd, eventually_ge_atTop 2] with n hn hn2
  have hln_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn
  have hsub := (abs_le.mp hn).2
  have h1 : (0 : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
  linarith

/-- **Corollary 12 Part 1 (`main.tex:458`) — `adj` Query Time**:
On any `R : IntTDRep n 1 (boxicityBound m)` packed in `SuccinctGraphAt`, `adjSweepCode` decides
`R.toGraph.Adj u v` in at most `4 * (291,000 * boxicityBound m + 291,000) + 50 = O(√(m log m))`
Word-RAM instructions. -/
theorem cor_bounded_edges_adj {n m addr w f : ℕ} {R : IntTDRep n 1 (boxicityBound m)}
    {x : Data 116} (u v : Fin n)
    (hfits : SuccinctGraphFits addr w f R) (hlayout : SuccinctGraphAt addr w f R x.mem)
    (hbase : x.regs AdjReg.base = addr) (hu : x.regs AdjReg.rUIn = u.val)
    (hv : x.regs AdjReg.rVIn = v.val) :
    ∃ y, ExecWithin w adjSweepCode x y (4 * (291000 * boxicityBound m + 291000) + 50) ∧
      (y.regs AdjReg.out = 1 ↔ R.toGraph.Adj u v) ∧
      (y.regs AdjReg.out = 0 ∨ y.regs AdjReg.out = 1) ∧
      y.mem = x.mem := by
  have hd : 0 < boxicityBound m := one_le_boxicityBound m
  rcases adjSweepCode_exec hd (R.isAxis1Separated_of_t_eq_one hd) u v hfits hlayout hbase hu hv
    with ⟨y, hy, ho, hb, _, _, _, hm⟩
  exact ⟨y, hy, ho, hb, hm⟩

/-! ### Corollary 12 Part 2 via Griggs–West & Even-`Δ` Gap (`main.tex:459`) -/

/-- Every finite graph `G` on `Fin n` with maximum degree `≤ Δ` is isomorphic to the graph of an
axis-1-separated normalized `((Δ + 2) / 2)`-interval representation (`d = 1`). -/
theorem cor_bounded_degree_intRep {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hΔ : ∀ v, G.degree v ≤ Δ) :
    ∃ R : IntTDRep n ((Δ + 2) / 2) 1,
      Nonempty (G ≃g R.toGraph) ∧ R.IsAxis1Separated (by omega) := by
  have hint : HasTDRep G ((Δ + 2) / 2) 1 :=
    hasTIntervalRep_iff.mp (exists_hasTIntervalRep_maxDegree G hΔ)
  rcases exists_intTDRep_of_hasTDRep (by omega : 1 ≤ (Δ + 2) / 2) le_rfl hint with
    ⟨R, hiso, hsep⟩
  exact ⟨R, hiso, hsep (Or.inl rfl)⟩

/-- **Corollary 12 Part 2 (`main.tex:459`) via Griggs–West for Odd `Δ`**:
When `Δ n` is odd and `log₂ (Δ n) = o(log₂ n)` (`Δ n ≤ n^Ct + 1`), combining Griggs–West
(`t n = (Δ n + 2) / 2`, so `2 * t n - 1 = Δ n`) with Theorem 3 achieves
`n * Δ n * log₂ n + o(n * Δ n * log₂ n)` bits, `O(Δ n)` Word-RAM `adj` time, and
`O((Δ n)^2 * (f n + log log (Δ n)) * (deg u + 1))` Word-RAM `neighbor` work. -/
theorem cor_bounded_degree_odd_space {Δ f w : ℕ → ℕ} {Cw : ℕ}
    (hodd : ∀ n, Odd (Δ n))
    (hlogΔ : (fun n : ℕ ↦ Real.logb 2 (Δ n : ℝ)) =o[atTop] (fun n : ℕ ↦ Real.logb 2 (n : ℝ)))
    (hf_top : Tendsto f atTop atTop)
    (hw1 : ∀ n, 1 ≤ w n) (hwU : ∀ n, w n ≤ Cw * (Nat.log 2 n + 1))
    (R : ∀ n, IntTDRep n ((Δ n + 2) / 2) 1) :
    (fun n : ℕ ↦
      ((w n * succinctGraphWords (w n) (f n) (R n) : ℕ) : ℝ) -
        (n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ)) =o[atTop]
    (fun n : ℕ ↦ (n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ)) := by
  have hΔ1 : ∀ n, 1 ≤ Δ n := fun n ↦ by rcases hodd n with ⟨k, hk⟩; omega
  have ht_poly : ∀ᶠ n in atTop, (Δ n + 2) / 2 ≤ n ^ 1 + 1 := by
    have hb := (isLittleO_iff.mp hlogΔ) (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [hb, eventually_ge_atTop 2] with n hn hn2
    have hln_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
    have hlΔ_nn : 0 ≤ Real.logb 2 (Δ n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hΔ1 n)
    rw [Real.norm_of_nonneg hlΔ_nn, Real.norm_of_nonneg hln_nn, one_mul] at hn
    have hleR : (Δ n : ℝ) ≤ (n : ℝ) := by
      by_contra hgt
      push Not at hgt
      have := Real.logb_lt_logb (b := 2) (by norm_num) (by exact_mod_cast (by omega : 0 < n)) hgt
      linarith
    have hleN : Δ n ≤ n := by exact_mod_cast hleR
    rw [pow_one]; omega
  have hsp := thm_tdintervalub_space_isLittleO (t := fun n ↦ (Δ n + 2) / 2) (d := fun _ ↦ 1)
    (Ct := 1) (fun _ ↦ by omega) (fun _ ↦ le_rfl) hf_top ht_poly hw1 hwU R
  rw [isLittleO_iff]
  intro ε hε
  have hs1 := (isLittleO_iff.mp hsp) (by positivity : 0 < ε / 4)
  have hs2 := (isLittleO_iff.mp hlogΔ) (by positivity : 0 < ε / 8)
  have hln_ev : ∀ᶠ n : ℕ in atTop, 16 / ε ≤ Real.logb 2 (n : ℝ) :=
    ((Real.tendsto_logb_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hs1, hs2, hln_ev, eventually_ge_atTop 4] with n h1 h2 hln hn4
  have hln_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  obtain ⟨k, hk⟩ := hodd n
  have ht_eq : (Δ n + 2) / 2 = k + 1 := by omega
  have h2t1 : 2 * (((Δ n + 2) / 2 : ℕ) : ℝ) - 1 = (Δ n : ℝ) := by
    rw [ht_eq, hk]; push_cast; ring
  have ht_le_Δ : (((Δ n + 2) / 2 : ℕ) : ℝ) ≤ (Δ n : ℝ) := by
    have : (Δ n + 2) / 2 ≤ Δ n := by omega
    exact_mod_cast this
  have hlogt_le : Real.logb 2 (((Δ n + 2) / 2 : ℕ) : ℝ) ≤ Real.logb 2 (Δ n : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < (Δ n + 2) / 2)) ht_le_Δ
  have hlΔ_nn : 0 ≤ Real.logb 2 (Δ n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hΔ1 n)
  rw [Real.norm_of_nonneg hlΔ_nn, Real.norm_of_nonneg hln_pos.le] at h2
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at h1 ⊢
  simp only [Nat.cast_one, mul_one, one_mul, h2t1] at h1
  have hterm2 : 2 * (((Δ n + 2) / 2 : ℕ) : ℝ) * (n : ℝ) *
      Real.logb 2 (((Δ n + 2) / 2 : ℕ) : ℝ) ≤
      (ε / 4) * ((n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have ha : Real.logb 2 (((Δ n + 2) / 2 : ℕ) : ℝ) ≤ (ε / 8) * Real.logb 2 (n : ℝ) :=
      hlogt_le.trans h2
    have hb : 0 ≤ 2 * (((Δ n + 2) / 2 : ℕ) : ℝ) * (n : ℝ) := by positivity
    calc 2 * (((Δ n + 2) / 2 : ℕ) : ℝ) * (n : ℝ) * Real.logb 2 (((Δ n + 2) / 2 : ℕ) : ℝ)
        ≤ 2 * (((Δ n + 2) / 2 : ℕ) : ℝ) * (n : ℝ) * ((ε / 8) * Real.logb 2 (n : ℝ)) :=
          mul_le_mul_of_nonneg_left ha hb
      _ ≤ 2 * (Δ n : ℝ) * (n : ℝ) * ((ε / 8) * Real.logb 2 (n : ℝ)) := by
          gcongr
      _ = (ε / 4) * ((n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ)) := by ring
  have hterm2_nn : 0 ≤ 2 * (((Δ n + 2) / 2 : ℕ) : ℝ) * (n : ℝ) *
      Real.logb 2 (((Δ n + 2) / 2 : ℕ) : ℝ) := by
    have : 0 ≤ Real.logb 2 (((Δ n + 2) / 2 : ℕ) : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ (Δ n + 2) / 2))
    positivity
  have h1' : |((w n * succinctGraphWords (w n) (f n) (R n) : ℕ) : ℝ) -
      ((Δ n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) +
        2 * (((Δ n + 2) / 2 : ℕ) : ℝ) * (n : ℝ) * Real.logb 2 (((Δ n + 2) / 2 : ℕ) : ℝ))| ≤
      (ε / 4) * ((n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ)) := by
    refine h1.trans ?_
    have : (((Δ n + 2) / 2 : ℕ) : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) ≤
        (n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ) := by
      calc (((Δ n + 2) / 2 : ℕ) : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ)
          ≤ (Δ n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by gcongr
        _ = (n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ) := by ring
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have htri := abs_le.mp h1'
  rw [abs_le]
  have halg : (Δ n : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) =
      (n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ) := by ring
  constructor <;> linarith

/-- **Even-`Δ` gap in the Griggs–West + Theorem 3 proof of Corollary 12 Part 2 (`main.tex:459`)**:
When `Δ = 2 * k ≥ 2` is even, Griggs–West yields `t = ⌈(Δ + 1) / 2⌉ = (Δ + 2) / 2 = k + 1`, so
`2 * t - 1 = Δ + 1` (not `Δ`). Thus the Theorem 3 space formula exceeds `n * Δ * log₂ n` by at
least `n * log₂ n` (which is `Θ((1 / Δ) * n Δ log₂ n)`, not `o(n Δ log₂ n)` for fixed even `Δ`). -/
theorem cor_bounded_degree_even_delta_gap {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    let Δ := 2 * k
    let t := (Δ + 2) / 2
    2 * t - 1 = Δ + 1 ∧
    (n : ℝ) * Real.logb 2 (n : ℝ) ≤
      ((2 * (t : ℝ) - 1) * (n : ℝ) * Real.logb 2 (n : ℝ) +
        2 * (t : ℝ) * (n : ℝ) * Real.logb 2 (t : ℝ)) -
      (n : ℝ) * (Δ : ℝ) * Real.logb 2 (n : ℝ) := by
  dsimp only
  have ht_eq : (2 * k + 2) / 2 = k + 1 := by omega
  refine ⟨by omega, ?_⟩
  have hlogt_nn : 0 ≤ Real.logb 2 (((2 * k + 2) / 2 : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ (2 * k + 2) / 2))
  have hterm : 0 ≤ 2 * (((2 * k + 2) / 2 : ℕ) : ℝ) * (n : ℝ) *
      Real.logb 2 (((2 * k + 2) / 2 : ℕ) : ℝ) := by positivity
  have hcast : 2 * (((2 * k + 2) / 2 : ℕ) : ℝ) - 1 = ((2 * k : ℕ) : ℝ) + 1 := by
    rw [ht_eq]; push_cast; ring
  rw [hcast]
  linarith [show (((2 * k : ℕ) : ℝ) + 1) * (n : ℝ) * Real.logb 2 (n : ℝ) -
    (n : ℝ) * ((2 * k : ℕ) : ℝ) * Real.logb 2 (n : ℝ) = (n : ℝ) * Real.logb 2 (n : ℝ) by ring]

/-! ### Corollary 12 Part 2 Complete Word-RAM Resolution for ALL `Δ ≥ 1` (`AdjListAt`) -/

/-- Sorted list of neighbor indices (`< n`) of vertex `u` in `G`. -/
def adjListNbrs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) : List ℕ :=
  ((List.finRange n).filter fun v ↦ decide (G.Adj u v)).map Fin.val

theorem adjListNbrs_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u : Fin n) :
    (adjListNbrs G u).length = G.degree u := by
  dsimp only [adjListNbrs]
  rw [List.length_map, ← SimpleGraph.card_neighborFinset_eq_degree,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext v
  simp [SimpleGraph.mem_neighborFinset]

theorem adjListNbrs_mem_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) : v.val ∈ adjListNbrs G u ↔ G.Adj u v := by
  dsimp only [adjListNbrs]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  exact ⟨fun ⟨w, hw, heq⟩ ↦ (Fin.ext heq) ▸ hw, fun h ↦ ⟨v, h, rfl⟩⟩

theorem adjListNbrs_lt_n {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) {x : ℕ} (hx : x ∈ adjListNbrs G u) : x < n := by
  dsimp only [adjListNbrs] at hx
  rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
  exact v.isLt

theorem adjListNbrs_strictMono {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) {i j : ℕ} (hi : i < (adjListNbrs G u).length)
    (hj : j < (adjListNbrs G u).length) (hij : i < j) :
    (adjListNbrs G u)[i] < (adjListNbrs G u)[j] := by
  have hpw_fr : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simpa [List.getElem_finRange] using hab
  have hpw : (adjListNbrs G u).Pairwise (· < ·) := by
    dsimp only [adjListNbrs]
    rw [List.pairwise_map]
    exact hpw_fr.filter _
  exact List.pairwise_iff_getElem.mp hpw i j hi hj hij

/-- Bit-packed degree array (`n` entries of `bitWidth (Δ + 1)` bits each). -/
def adjListDegBits {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ : ℕ) : List Bool :=
  encodeArray (bitWidth (Δ + 1)) (List.ofFn fun u : Fin n ↦ G.degree u)

/-- Bit-packed fixed-stride neighbor table (`n * Δ` entries of `bitWidth n` bits each). -/
def adjListTblBits {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (Δ : ℕ) : List Bool :=
  encodeArray (bitWidth n) (List.ofFn fun idx : Fin (n * Δ) ↦
    if 0 < Δ then
      (adjListNbrs G ⟨idx.val / Δ,
        Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (Nat.mul_comm n Δ))⟩).getD
        (idx.val % Δ) 0
    else 0)

/-- Word count of the fixed-stride bit-packed adjacency-list layout `AdjListAt`. -/
@[expose] def adjListWords (w Δ n : ℕ) : ℕ :=
  6 + wordCount w (n * bitWidth (Δ + 1)) + wordCount w (n * Δ * bitWidth n)

/-- Semantic equation for `adjListWords`. -/
theorem adjListWords_eq (w Δ n : ℕ) :
    adjListWords w Δ n =
      6 + wordCount w (n * bitWidth (Δ + 1)) + wordCount w (n * Δ * bitWidth n) := rfl

/-- Word-RAM memory layout predicate for the fixed-stride bit-packed adjacency-list structure:
6-word header `[n, Δ, bitWidth (Δ + 1), bitWidth n, degBase, tblBase]` followed by packed degree
array and packed `n × Δ` neighbor table. -/
@[expose] def AdjListAt {n : ℕ} (addr w Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (mem : ℕ → ℕ) : Prop :=
  let degBase := addr + 6
  let tblBase := degBase + wordCount w (n * bitWidth (Δ + 1))
  mem (addr + 0) = n ∧
  mem (addr + 1) = Δ ∧
  mem (addr + 2) = bitWidth (Δ + 1) ∧
  mem (addr + 3) = bitWidth n ∧
  mem (addr + 4) = degBase ∧
  mem (addr + 5) = tblBase ∧
  BitsAt degBase w (adjListDegBits G Δ) mem ∧
  BitsAt tblBase w (adjListTblBits G Δ) mem

/-- Word-size fit predicate for `AdjListAt`. -/
@[expose] def AdjListFits (addr w Δ n : ℕ) : Prop :=
  2 ≤ w ∧
  1 ≤ Δ ∧
  bitWidth (Δ + 1) < w ∧
  bitWidth n < w ∧
  Fits w (addr + adjListWords w Δ n + 16) ∧
  Fits w (n * Δ * bitWidth n + 16) ∧
  Fits w (n * bitWidth (Δ + 1) + 16) ∧
  Fits w (Δ + 16) ∧
  Fits w (n + 16)

/-- Explicit memory packer for `AdjListAt` touching only `[addr, addr + adjListWords w Δ n)`. -/
def packAdjListMem {n : ℕ} (addr w Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (mem : ℕ → ℕ) : ℕ → ℕ :=
  let degBase := addr + 6
  let tblBase := degBase + wordCount w (n * bitWidth (Δ + 1))
  let mem1 := packBitsMem tblBase w (adjListTblBits G Δ) mem
  let mem2 := packBitsMem degBase w (adjListDegBits G Δ) mem1
  fun a ↦
    if a = addr + 0 then n
    else if a = addr + 1 then Δ
    else if a = addr + 2 then bitWidth (Δ + 1)
    else if a = addr + 3 then bitWidth n
    else if a = addr + 4 then degBase
    else if a = addr + 5 then tblBase
    else mem2 a

theorem packAdjListMem_layout {n : ℕ} (addr w Δ : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (mem : ℕ → ℕ) :
    AdjListAt addr w Δ G (packAdjListMem addr w Δ G mem) := by
  have hlenD : (adjListDegBits G Δ).length = n * bitWidth (Δ + 1) := by
    simp [adjListDegBits]
  have hlenT : (adjListTblBits G Δ).length = n * Δ * bitWidth n := by
    simp [adjListTblBits]
  refine ⟨by simp [packAdjListMem], by simp [packAdjListMem], by simp [packAdjListMem],
    by simp [packAdjListMem], by simp [packAdjListMem], by simp [packAdjListMem], ?_, ?_⟩
  · rw [bitsAt_iff]
    intro q hq
    have hne : ∀ k < 6, addr + 6 + q ≠ addr + k := fun k hk ↦ by omega
    dsimp only [packAdjListMem]
    simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
      hne 4 (by omega), hne 5 (by omega), ↓reduceIte]
    exact bitsAt_iff.mp (bitsAt_packBitsMem (addr + 6) w (adjListDegBits G Δ) _) q hq
  · rw [bitsAt_iff]
    intro q hq
    have hne : ∀ k < 6, addr + 6 + wordCount w (n * bitWidth (Δ + 1)) + q ≠ addr + k :=
      fun k hk ↦ by omega
    dsimp only [packAdjListMem]
    simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
      hne 4 (by omega), hne 5 (by omega), ↓reduceIte]
    rw [packBitsMem_eq_of_outside (adjListDegBits G Δ) _ (Or.inr (by rw [hlenD]; omega))]
    exact bitsAt_iff.mp (bitsAt_packBitsMem _ w (adjListTblBits G Δ) mem) q hq

theorem adjListAt_of_eq_on {n : ℕ} {addr w Δ : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {mem₁ mem₂ : ℕ → ℕ} (h : AdjListAt addr w Δ G mem₁)
    (heq : ∀ a, addr ≤ a → a < addr + adjListWords w Δ n → mem₂ a = mem₁ a) :
    AdjListAt addr w Δ G mem₂ := by
  obtain ⟨h0, h1, h2, h3, h4, h5, hD, hT⟩ := h
  rw [bitsAt_iff] at hD hT
  have hlenD : (adjListDegBits G Δ).length = n * bitWidth (Δ + 1) := by simp [adjListDegBits]
  have hlenT : (adjListTblBits G Δ).length = n * Δ * bitWidth n := by simp [adjListTblBits]
  refine ⟨by rw [heq _ (by omega) (by dsimp [adjListWords]; omega), h0],
    by rw [heq _ (by omega) (by dsimp [adjListWords]; omega), h1],
    by rw [heq _ (by omega) (by dsimp [adjListWords]; omega), h2],
    by rw [heq _ (by omega) (by dsimp [adjListWords]; omega), h3],
    by rw [heq _ (by omega) (by dsimp [adjListWords]; omega), h4],
    by rw [heq _ (by omega) (by dsimp [adjListWords]; omega), h5],
    bitsAt_iff.mpr fun q hq ↦ by
      rw [heq _ (by omega) (by rw [hlenD] at hq; dsimp [adjListWords]; omega)]
      exact hD q hq,
    bitsAt_iff.mpr fun q hq ↦ by
      rw [heq _ (by omega) (by rw [hlenT] at hq; dsimp [adjListWords]; omega)]
      exact hT q hq⟩

private lemma read_adjListDegBits {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hΔ : ∀ v, G.degree v ≤ Δ) (u : Fin n) :
    bitsToNat (((adjListDegBits G Δ).drop (u.val * bitWidth (Δ + 1))).take (bitWidth (Δ + 1))) =
      G.degree u := by
  dsimp only [adjListDegBits]
  rw [bitsToNat_slice_encodeArray _ _ u.val (by simp)]
  simp only [List.getElem_ofFn]
  exact Nat.mod_eq_of_lt (lt_two_pow_bitWidth (by have := hΔ u; omega : G.degree u ≤ Δ + 1))

private lemma read_adjListTblBits {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hΔ : 1 ≤ Δ) (u : Fin n) {i : ℕ} (hi : i < G.degree u) (hiΔ : i < Δ) :
    bitsToNat (((adjListTblBits G Δ).drop ((u.val * Δ + i) * bitWidth n)).take (bitWidth n)) =
      (adjListNbrs G u)[i]'(by rw [adjListNbrs_length]; exact hi) := by
  have hΔ0 : 0 < Δ := by omega
  have hidx_lt : u.val * Δ + i < n * Δ := by
    have h1 : (u.val + 1) * Δ ≤ n * Δ := Nat.mul_le_mul_right Δ u.isLt
    have h2 : (u.val + 1) * Δ = u.val * Δ + Δ := by ring
    omega
  dsimp only [adjListTblBits]
  rw [bitsToNat_slice_encodeArray _ _ (u.val * Δ + i) (by simp [hidx_lt])]
  simp only [List.getElem_ofFn, hΔ0, ↓reduceIte]
  have hdiv : (u.val * Δ + i) / Δ = u.val := by
    rw [Nat.mul_comm u.val Δ, Nat.mul_add_div hΔ0, Nat.div_eq_of_lt hiΔ, add_zero]
  have hmod : (u.val * Δ + i) % Δ = i := by
    rw [Nat.mul_comm u.val Δ, Nat.mul_add_mod, Nat.mod_eq_of_lt hiΔ]
  have hu_eq : (⟨(u.val * Δ + i) / Δ,
      Nat.div_lt_of_lt_mul (by have h := hidx_lt; rwa [Nat.mul_comm n Δ] at h)⟩ :
      Fin n) = u := Fin.ext hdiv
  have hi_len : i < (adjListNbrs G u).length := by rw [adjListNbrs_length]; exact hi
  rw [hu_eq, hmod, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, Option.getD_some]
  exact Nat.mod_eq_of_lt
    (lt_two_pow_bitWidth (le_of_lt (adjListNbrs_lt_n G u (List.getElem_mem _))))

namespace ALReg
/-- Base address register of the `AdjListAt` structure. -/
@[expose] def base : Fin 26 := 0
/-- Input vertex register `u`. -/
@[expose] def rU : Fin 26 := 1
/-- Input vertex register `v` (or output buffer address for neighbor listing). -/
@[expose] def rV : Fin 26 := 2
/-- Output register (adjacency bit or degree/count). -/
@[expose] def out : Fin 26 := 3
/-- Register caching maximum degree bound `Δ`. -/
@[expose] def rD : Fin 26 := 4
/-- Register caching degree entry bit-width `bitWidth (Δ + 1)`. -/
@[expose] def rBwD : Fin 26 := 5
/-- Register caching vertex ID bit-width `bitWidth n`. -/
@[expose] def rBwV : Fin 26 := 6
/-- Register caching base address of the packed degree array. -/
@[expose] def rDegB : Fin 26 := 7
/-- Register caching base address of the packed neighbor table. -/
@[expose] def rTblB : Fin 26 := 8
/-- Register caching `G.degree u`. -/
@[expose] def rDeg : Fin 26 := 9
/-- Loop counter register `i` scanning neighbors of `u`. -/
@[expose] def rI : Fin 26 := 10
/-- Register caching row offset `u * Δ` in the neighbor table. -/
@[expose] def rRow : Fin 26 := 11
/-- Constant-one register. -/
@[expose] def rOne : Fin 26 := 12
/-- Scratch register `t1`. -/
@[expose] def t1 : Fin 26 := 13
/-- Register embedding of `ReadBitsReg` (`Fin 10`) into `Fin 26`. -/
@[expose] def rbMap : Fin 10 → Fin 26 := fun k ↦ ⟨16 + k.val, by omega⟩
/-- `rbMap` is injective. -/
theorem rbMap_inj : Function.Injective rbMap := by
  intro a b h; apply Fin.ext; have := congrArg Fin.val h; dsimp [rbMap] at this; omega
/-- Embedded `ReadBitsReg.base` register. -/
@[expose] def rbBase : Fin 26 := rbMap ReadBitsReg.base
/-- Embedded `ReadBitsReg.pos` register. -/
@[expose] def rbPos : Fin 26 := rbMap ReadBitsReg.pos
/-- Embedded `ReadBitsReg.len` register. -/
@[expose] def rbLen : Fin 26 := rbMap ReadBitsReg.len
/-- Embedded `ReadBitsReg.out` register. -/
@[expose] def rbOut : Fin 26 := rbMap ReadBitsReg.out
end ALReg

/-- Fixed `O(Δ)` Word-RAM `adj(u, v)` program on `AdjListAt`. -/
def adjListAdjCode : Code .standard 26 :=
  open ALReg in
  let init : Code .standard 26 :=
    (ram[rOne ← #1;
      t1 ← base + rOne; rD ← *t1;
      t1 ← #2; t1 ← base + t1; rBwD ← *t1;
      t1 ← #3; t1 ← base + t1; rBwV ← *t1;
      t1 ← #4; t1 ← base + t1; rDegB ← *t1;
      t1 ← #5; t1 ← base + t1; rTblB ← *t1;
      rbBase ← rDegB; rbPos ← rU * rBwD; rbLen ← rBwD]).seq <|
    (readBitsCode.rename rbMap).seq <|
    (ram[rDeg ← rbOut; rRow ← rU * rD; rI ← #0; out ← #0])
  let body : Code .standard 26 :=
    (ram[t1 ← rRow + rI; rbBase ← rTblB; rbPos ← t1 * rBwV; rbLen ← rBwV]).seq <|
    (readBitsCode.rename rbMap).seq <|
    (Code.branch (.eq rbOut rV) (ram[out ← #1]) (clNoop out)).seq <|
    (ram[rI ← rI + rOne])
  init.seq (Code.loop (.lt rI rDeg) body)

/-- **Corollary 12 Part 2 (`adj` for all `Δ ≥ 1`)**:
`adjListAdjCode` decides `G.Adj u v` in at most `30 * Δ + 50` (`O(Δ)`) Word-RAM instructions on
`AdjListAt`, without modifying memory. -/
theorem adjListAdjCode_exec {n addr w Δ : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {x : Data 26} (hΔ : ∀ v, G.degree v ≤ Δ) (u v : Fin n)
    (hfits : AdjListFits addr w Δ n) (hlayout : AdjListAt addr w Δ G x.mem)
    (hbase : x.regs ALReg.base = addr) (hu : x.regs ALReg.rU = u.val)
    (hv : x.regs ALReg.rV = v.val) :
    ∃ y, ExecWithin w adjListAdjCode x y (30 * Δ + 50) ∧
      (y.regs ALReg.out = 1 ↔ G.Adj u v) ∧
      (y.regs ALReg.out = 0 ∨ y.regs ALReg.out = 1) ∧
      y.mem = x.mem := by
  classical
  obtain ⟨hw2, hΔ1, hbwD, hbwV, hfitTot, hfitTbl, hfitDeg, hfitΔ, _⟩ := hfits
  obtain ⟨_, hmΔ, hmBwD, hmBwV, hmDegB, hmTblB, hDegAt, hTblAt⟩ := hlayout
  have hlenD : (adjListDegBits G Δ).length = n * bitWidth (Δ + 1) := by simp [adjListDegBits]
  have hlenT : (adjListTblBits G Δ).length = n * Δ * bitWidth n := by simp [adjListTblBits]
  have hfit_le : ∀ z, z ≤ addr + adjListWords w Δ n + 16 → Fits w z := fun z hz ↦
    lt_of_le_of_lt hz hfitTot
  have hf0 : Fits w 0 := Nat.two_pow_pos w
  have hf1 : Fits w 1 := hfit_le 1 (by omega)
  have hf2 : Fits w 2 := hfit_le 2 (by omega)
  have hf3 : Fits w 3 := hfit_le 3 (by omega)
  have hf4 : Fits w 4 := hfit_le 4 (by omega)
  have hf5 : Fits w 5 := hfit_le 5 (by omega)
  have hfa1 : Fits w (addr + 1) := hfit_le _ (by omega)
  have hfa2 : Fits w (addr + 2) := hfit_le _ (by omega)
  have hfa3 : Fits w (addr + 3) := hfit_le _ (by omega)
  have hfa4 : Fits w (addr + 4) := hfit_le _ (by omega)
  have hfa5 : Fits w (addr + 5) := hfit_le _ (by omega)
  have huBwD_le : u.val * bitWidth (Δ + 1) + bitWidth (Δ + 1) ≤ n * bitWidth (Δ + 1) := by
    have h1 : (u.val + 1) * bitWidth (Δ + 1) ≤ n * bitWidth (Δ + 1) :=
      Nat.mul_le_mul_right _ u.isLt
    have h2 : (u.val + 1) * bitWidth (Δ + 1) = u.val * bitWidth (Δ + 1) + bitWidth (Δ + 1) := by
      ring
    omega
  have hfUBwD : Fits w (u.val * bitWidth (Δ + 1)) := lt_of_le_of_lt (by omega) hfitDeg
  have hfUD : Fits w (u.val * Δ) := by
    have h1 : u.val * Δ ≤ n * Δ * bitWidth n := by
      have hbw1 : 1 ≤ bitWidth n := one_le_bitWidth n
      calc u.val * Δ ≤ n * Δ := Nat.mul_le_mul_right Δ u.isLt.le
        _ ≤ n * Δ * bitWidth n := Nat.le_mul_of_pos_right _ hbw1
    exact lt_of_le_of_lt (by omega) hfitTbl
  unfold adjListAdjCode
  set body : Code .standard 26 := open ALReg in
    (ram[t1 ← rRow + rI; rbBase ← rTblB; rbPos ← t1 * rBwV; rbLen ← rBwV]).seq <|
    (readBitsCode.rename rbMap).seq <|
    (Code.branch (.eq rbOut rV) (ram[out ← #1]) (clNoop out)).seq <|
    (ram[rI ← rI + rOne])
  have hp1 : ∃ u1, ExecWithin w (open ALReg in (ram[rOne ← #1;
      t1 ← base + rOne; rD ← *t1;
      t1 ← #2; t1 ← base + t1; rBwD ← *t1;
      t1 ← #3; t1 ← base + t1; rBwV ← *t1;
      t1 ← #4; t1 ← base + t1; rDegB ← *t1;
      t1 ← #5; t1 ← base + t1; rTblB ← *t1;
      rbBase ← rDegB; rbPos ← rU * rBwD; rbLen ← rBwD] : Code .standard 26)) x u1 18 ∧
      u1.regs ALReg.rU = u.val ∧ u1.regs ALReg.rV = v.val ∧ u1.regs ALReg.rD = Δ ∧
      u1.regs ALReg.rBwV = bitWidth n ∧
      u1.regs ALReg.rTblB = addr + 6 + wordCount w (n * bitWidth (Δ + 1)) ∧
      u1.regs ALReg.rOne = 1 ∧
      u1.regs ALReg.rbBase = addr + 6 ∧
      u1.regs ALReg.rbPos = u.val * bitWidth (Δ + 1) ∧
      u1.regs ALReg.rbLen = bitWidth (Δ + 1) ∧ u1.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hbase, hu, hmΔ, hmBwD, hmBwV, hmDegB, hmTblB, hf1, hf2, hf3, hf4, hf5,
      hfa1, hfa2, hfa3, hfa4, hfa5, hfUBwD]
    wram_simp [hu, hv, hmΔ, hmBwD, hmBwV, hmDegB, hmTblB]
  rcases hp1 with ⟨u1, hu1, h1u, h1v, h1D, h1bwV, h1tblB, h1o, h1rbb, h1rbp, h1rbl, h1m⟩
  rcases readBitsCode_exec hw2 (one_le_bitWidth (Δ + 1)) hbwD (by rw [hlenD]; exact huBwD_le)
      (h1m ▸ hDegAt) (by rw [hlenD]; exact hfit_le _ (by dsimp [adjListWords]; omega))
      (lt_of_le_of_lt (by omega) hfitDeg) (x := u1.comap ALReg.rbMap) h1rbb h1rbp h1rbl with
    ⟨w1, hw1, hw1o, _, _, _, hw1m⟩
  set u2 := w1.extend ALReg.rbMap u1
  have hu2 : ExecWithin w (readBitsCode.rename ALReg.rbMap) u1 u2 18 :=
    hw1.rename ALReg.rbMap_inj
  have hk1 : ∀ r : Fin 26, r.val < 16 → u2.regs r = u1.regs r :=
    extend_lt (fun _ ↦ by dsimp [ALReg.rbMap]; omega) w1 u1
  have h2o : u2.regs ALReg.rbOut = G.degree u := by
    change Function.extend ALReg.rbMap w1.regs u1.regs (ALReg.rbMap ReadBitsReg.out) = _
    rw [ALReg.rbMap_inj.extend_apply, hw1o, read_adjListDegBits G hΔ u]
  have h2m : u2.mem = x.mem := hw1m.trans h1m
  have hp2 : ∃ s0, ExecWithin w (open ALReg in (ram[
      rDeg ← rbOut; rRow ← rU * rD; rI ← #0; out ← #0] : Code .standard 26)) u2 s0 4 ∧
      s0.regs ALReg.rV = v.val ∧ s0.regs ALReg.rBwV = bitWidth n ∧
      s0.regs ALReg.rTblB = addr + 6 + wordCount w (n * bitWidth (Δ + 1)) ∧
      s0.regs ALReg.rDeg = G.degree u ∧ s0.regs ALReg.rRow = u.val * Δ ∧
      s0.regs ALReg.rI = 0 ∧ s0.regs ALReg.out = 0 ∧ s0.regs ALReg.rOne = 1 ∧ s0.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [h2o, (hk1 _ (by decide)).trans h1u, (hk1 _ (by decide)).trans h1D, hf0, hfUD]
    wram_simp [h2o, (hk1 _ (by decide)).trans h1u, (hk1 _ (by decide)).trans h1v,
      (hk1 _ (by decide)).trans h1D, (hk1 _ (by decide)).trans h1bwV,
      (hk1 _ (by decide)).trans h1tblB, (hk1 _ (by decide)).trans h1o, h2m]
  rcases hp2 with ⟨s0, hs0, h0v, h0bwV, h0tblB, h0deg, h0row, h0i, h0out, h0o, h0m⟩
  have hloop : ∀ (m i0 : ℕ) (cur : Data 26) (hmi : m + i0 = G.degree u),
      cur.regs ALReg.rV = v.val → cur.regs ALReg.rBwV = bitWidth n →
      cur.regs ALReg.rTblB = addr + 6 + wordCount w (n * bitWidth (Δ + 1)) →
      cur.regs ALReg.rDeg = G.degree u → cur.regs ALReg.rRow = u.val * Δ →
      cur.regs ALReg.rI = i0 → cur.regs ALReg.rOne = 1 →
      cur.regs ALReg.out = (if ∃ k, ∃ hk : k < i0,
        (adjListNbrs G u)[k]'(by rw [adjListNbrs_length]; omega) = v.val then 1 else 0) →
      cur.mem = x.mem →
      ∃ y, ExecWithin w (.loop (.lt ALReg.rI ALReg.rDeg) body) cur y (m * 30 + 2) ∧
        y.regs ALReg.out = (if v.val ∈ adjListNbrs G u then 1 else 0) ∧
        y.mem = x.mem := by
    intro m
    induction m with
    | zero =>
      intro i0 cur hmi _ _ _ hcdeg _ hci _ hcout hcm
      have hexit := ExecWithin.loop_exit (w := w) (cond := .lt ALReg.rI ALReg.rDeg) (body := body)
        (by change ¬ cur.regs _ < cur.regs _; rw [hci, hcdeg]; omega)
      refine ⟨cur, hexit.mono (by omega), ?_, hcm⟩
      rw [hcout]; congr 1; apply propext
      rw [List.mem_iff_getElem]
      constructor
      · rintro ⟨k, hk, heq⟩; exact ⟨k, by rw [adjListNbrs_length]; omega, heq⟩
      · rintro ⟨k, hk, heq⟩; rw [adjListNbrs_length] at hk; exact ⟨k, by omega, heq⟩
    | succ m ih =>
      intro i0 cur hmi hcv hcbwV hctblB hcdeg hcrow hci hco hcout hcm
      have hi0_lt : i0 < G.degree u := by omega
      have hi0_Δ : i0 < Δ := lt_of_lt_of_le hi0_lt (hΔ u)
      have hidx_lt : u.val * Δ + i0 < n * Δ := by
        have h1 : (u.val + 1) * Δ ≤ n * Δ := Nat.mul_le_mul_right Δ u.isLt
        have h2 : (u.val + 1) * Δ = u.val * Δ + Δ := by ring
        omega
      have hpos_le : (u.val * Δ + i0) * bitWidth n + bitWidth n ≤ n * Δ * bitWidth n := by
        have h1 : (u.val * Δ + i0 + 1) * bitWidth n ≤ n * Δ * bitWidth n :=
          Nat.mul_le_mul_right _ hidx_lt
        have h2 : (u.val * Δ + i0 + 1) * bitWidth n =
            (u.val * Δ + i0) * bitWidth n + bitWidth n := by ring
        omega
      have hfIdx : Fits w (u.val * Δ + i0) := by
        have h1 : u.val * Δ + i0 ≤ n * Δ * bitWidth n :=
          le_trans hidx_lt.le (Nat.le_mul_of_pos_right _ (one_le_bitWidth n))
        exact lt_of_le_of_lt (by omega) hfitTbl
      have hfPos : Fits w ((u.val * Δ + i0) * bitWidth n) := lt_of_le_of_lt (by omega) hfitTbl
      have hfI1 : Fits w (i0 + 1) := lt_of_le_of_lt (by omega) hfitΔ
      have hsp1 : ∃ z1, ExecWithin w (open ALReg in (ram[
          t1 ← rRow + rI; rbBase ← rTblB; rbPos ← t1 * rBwV; rbLen ← rBwV] : Code .standard 26))
          cur z1 4 ∧ z1.regs ALReg.rV = v.val ∧ z1.regs ALReg.rBwV = bitWidth n ∧
          z1.regs ALReg.rTblB = addr + 6 + wordCount w (n * bitWidth (Δ + 1)) ∧
          z1.regs ALReg.rDeg = G.degree u ∧ z1.regs ALReg.rRow = u.val * Δ ∧
          z1.regs ALReg.rI = i0 ∧ z1.regs ALReg.rOne = 1 ∧
          z1.regs ALReg.out = cur.regs ALReg.out ∧
          z1.regs ALReg.rbBase = addr + 6 + wordCount w (n * bitWidth (Δ + 1)) ∧
          z1.regs ALReg.rbPos = (u.val * Δ + i0) * bitWidth n ∧
          z1.regs ALReg.rbLen = bitWidth n ∧ z1.mem = x.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [hcrow, hci, hctblB, hcbwV, hfIdx, hfPos]
        wram_simp [hcv, hcbwV, hctblB, hcdeg, hcrow, hci, hco, hcm]
      rcases hsp1 with ⟨z1, hz1, h1v', h1bwV', h1tblB', h1deg', h1row', h1i', h1o', h1out',
        h1rbb', h1rbp', h1rbl', h1m'⟩
      rcases readBitsCode_exec hw2 (one_le_bitWidth n) hbwV (by rw [hlenT]; exact hpos_le)
          (h1m' ▸ hTblAt) (by rw [hlenT]; exact hfit_le _ (by dsimp [adjListWords]; omega))
          (lt_of_le_of_lt (by omega) hfitTbl) (x := z1.comap ALReg.rbMap) h1rbb' h1rbp' h1rbl' with
        ⟨w2, hw2', hw2o, _, _, _, hw2m⟩
      set z2 := w2.extend ALReg.rbMap z1
      have hz2 : ExecWithin w (readBitsCode.rename ALReg.rbMap) z1 z2 18 :=
        hw2'.rename ALReg.rbMap_inj
      have hk2 : ∀ r : Fin 26, r.val < 16 → z2.regs r = z1.regs r :=
        extend_lt (fun _ ↦ by dsimp [ALReg.rbMap]; omega) w2 z1
      have h2o' : z2.regs ALReg.rbOut =
          (adjListNbrs G u)[i0]'(by rw [adjListNbrs_length]; exact hi0_lt) := by
        change Function.extend ALReg.rbMap w2.regs z1.regs (ALReg.rbMap ReadBitsReg.out) = _
        rw [ALReg.rbMap_inj.extend_apply, hw2o, read_adjListTblBits G hΔ1 u hi0_lt hi0_Δ]
      have h2m' : z2.mem = x.mem := hw2m.trans h1m'
      have hbr : ∃ z3, ExecWithin w (open ALReg in
          (Code.branch (.eq rbOut rV) (ram[out ← #1]) (clNoop out) : Code .standard 26)) z2 z3 3 ∧
          z3.regs ALReg.rV = v.val ∧ z3.regs ALReg.rBwV = bitWidth n ∧
          z3.regs ALReg.rTblB = addr + 6 + wordCount w (n * bitWidth (Δ + 1)) ∧
          z3.regs ALReg.rDeg = G.degree u ∧ z3.regs ALReg.rRow = u.val * Δ ∧
          z3.regs ALReg.rI = i0 ∧ z3.regs ALReg.rOne = 1 ∧
          z3.regs ALReg.out = (if ∃ k, ∃ hk : k < i0 + 1,
            (adjListNbrs G u)[k]'(by rw [adjListNbrs_length]; omega) = v.val then 1 else 0) ∧
          z3.mem = x.mem := by
        by_cases heq : (adjListNbrs G u)[i0]'(by rw [adjListNbrs_length]; exact hi0_lt) = v.val
        · have hset : ∃ z3, ExecWithin w (open ALReg in (ram[out ← #1] : Code .standard 26))
              z2 z3 1 ∧ z3.regs ALReg.rV = v.val ∧ z3.regs ALReg.rBwV = bitWidth n ∧
              z3.regs ALReg.rTblB = addr + 6 + wordCount w (n * bitWidth (Δ + 1)) ∧
              z3.regs ALReg.rDeg = G.degree u ∧ z3.regs ALReg.rRow = u.val * Δ ∧
              z3.regs ALReg.rI = i0 ∧ z3.regs ALReg.rOne = 1 ∧ z3.regs ALReg.out = 1 ∧
              z3.mem = x.mem := by
            refine WP.exists_execWithin ?_; wram_exec [hf1]
            wram_simp [(hk2 _ (by decide)).trans h1v', (hk2 _ (by decide)).trans h1bwV',
              (hk2 _ (by decide)).trans h1tblB', (hk2 _ (by decide)).trans h1deg',
              (hk2 _ (by decide)).trans h1row', (hk2 _ (by decide)).trans h1i',
              (hk2 _ (by decide)).trans h1o', h2m']
          rcases hset with ⟨z3, hz3, h3v, h3bwV, h3tblB, h3deg, h3row, h3i, h3o, h3out, h3m⟩
          have hex : ∃ k, ∃ hk : k < i0 + 1,
              (adjListNbrs G u)[k]'(by rw [adjListNbrs_length]; omega) = v.val :=
            ⟨i0, Nat.lt_succ_self i0, heq⟩
          refine ⟨z3, (hz3.branch_pos (cond := .eq ALReg.rbOut ALReg.rV)
            (by
              change z2.regs _ = z2.regs _
              rw [h2o', (hk2 _ (by decide)).trans h1v']; exact heq)).mono
            (by omega), h3v, h3bwV, h3tblB, h3deg, h3row, h3i, h3o, ?_, h3m⟩
          rw [h3out]; exact (ite_eq_left_iff.mpr fun h ↦ (h hex).elim).symm
        · refine ⟨z2, (execWithin_clNoop.branch_neg (cond := .eq ALReg.rbOut ALReg.rV)
            (by
              change z2.regs _ ≠ z2.regs _
              rw [h2o', (hk2 _ (by decide)).trans h1v']; exact heq)).mono
            (by omega), (hk2 _ (by decide)).trans h1v', (hk2 _ (by decide)).trans h1bwV',
            (hk2 _ (by decide)).trans h1tblB', (hk2 _ (by decide)).trans h1deg',
            (hk2 _ (by decide)).trans h1row', (hk2 _ (by decide)).trans h1i',
            (hk2 _ (by decide)).trans h1o', ?_, h2m'⟩
          rw [(hk2 _ (by decide)).trans h1out', hcout]
          congr 1; apply propext
          constructor
          · rintro ⟨k, hk, hkEq⟩; exact ⟨k, by omega, hkEq⟩
          · rintro ⟨k, hk, hkEq⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact ⟨k, hlt, hkEq⟩
            · exact (heq hkEq).elim
      rcases hbr with ⟨z3, hz3, h3v, h3bwV, h3tblB, h3deg, h3row, h3i, h3o, h3out, h3m⟩
      have hinc : ∃ nxt, ExecWithin w (open ALReg in (ram[rI ← rI + rOne] : Code .standard 26))
          z3 nxt 1 ∧ nxt.regs ALReg.rV = v.val ∧ nxt.regs ALReg.rBwV = bitWidth n ∧
          nxt.regs ALReg.rTblB = addr + 6 + wordCount w (n * bitWidth (Δ + 1)) ∧
          nxt.regs ALReg.rDeg = G.degree u ∧ nxt.regs ALReg.rRow = u.val * Δ ∧
          nxt.regs ALReg.rI = i0 + 1 ∧ nxt.regs ALReg.rOne = 1 ∧
          nxt.regs ALReg.out = z3.regs ALReg.out ∧ nxt.mem = x.mem := by
        refine WP.exists_execWithin ?_; wram_exec [h3i, h3o, hfI1]
        wram_simp [h3v, h3bwV, h3tblB, h3deg, h3row, h3i, h3o, h3m]
      rcases hinc with ⟨nxt, hnxt, hnv, hnbwV, hntblB, hndeg, hnrow, hni, hno, hnout, hnm⟩
      rcases ih (i0 + 1) nxt (by omega) hnv hnbwV hntblB hndeg hnrow hni hno
          (hnout.trans h3out) hnm with ⟨y, hy, hyo, hym⟩
      have hiter := ExecWithin.loop_iter
        (by change cur.regs _ < cur.regs _; rw [hci, hcdeg]; omega)
        (hz1.seq (hz2.seq (hz3.seq hnxt))) hy
      exact ⟨y, hiter.mono (by omega), hyo, hym⟩
  rcases hloop (G.degree u) 0 s0 (by omega) h0v h0bwV h0tblB h0deg h0row h0i h0o
      (by simp [h0out]) h0m with ⟨y, hy, hyo, hym⟩
  have hdegΔ : G.degree u ≤ Δ := hΔ u
  refine ⟨y, ((hu1.seq (hu2.seq hs0)).seq hy).mono (by omega), ?_, ?_, hym⟩
  · rw [hyo]
    by_cases h : G.Adj u v
    · have hm : v.val ∈ adjListNbrs G u := (adjListNbrs_mem_iff G u v).mpr h
      simp [hm, h]
    · have hm : v.val ∉ adjListNbrs G u := mt (adjListNbrs_mem_iff G u v).mp h
      simp [hm, h]
  · rw [hyo]; split_ifs <;> simp

/-- Fixed `O(deg u + 1)` Word-RAM `neighbor(u)` program on `AdjListAt` writing all neighbors of `u`
into `[outBuf, outBuf + deg u)` in strictly increasing order and returning `deg u` in
`ALReg.out`. -/
def adjListNeighborCode : Code .standard 26 :=
  open ALReg in
  let init : Code .standard 26 :=
    (ram[rOne ← #1;
      t1 ← base + rOne; rD ← *t1;
      t1 ← #2; t1 ← base + t1; rBwD ← *t1;
      t1 ← #3; t1 ← base + t1; rBwV ← *t1;
      t1 ← #4; t1 ← base + t1; rDegB ← *t1;
      t1 ← #5; t1 ← base + t1; rTblB ← *t1;
      rbBase ← rDegB; rbPos ← rU * rBwD; rbLen ← rBwD]).seq <|
    (readBitsCode.rename rbMap).seq <|
    (ram[rDeg ← rbOut; out ← rbOut; rRow ← rU * rD; rI ← #0])
  let body : Code .standard 26 :=
    (ram[t1 ← rRow + rI; rbBase ← rTblB; rbPos ← t1 * rBwV; rbLen ← rBwV]).seq <|
    (readBitsCode.rename rbMap).seq <|
    (ram[t1 ← rV + rI; *t1 ← rbOut; rI ← rI + rOne])
  init.seq (Code.loop (.lt rI rDeg) body)

/-- **Corollary 12 Part 2 (`neighbor` for all `Δ ≥ 1`)**:
`adjListNeighborCode` writes all neighbors of `u` into `[outBuf, outBuf + deg u)` in strictly
increasing order within `30 * G.degree u + 50` (`O(deg u + 1)`) Word-RAM instructions. -/
theorem adjListNeighborCode_exec {n addr w Δ outBuf : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {x : Data 26} (hΔ : ∀ v, G.degree v ≤ Δ) (u : Fin n)
    (hfits : AdjListFits addr w Δ n) (hfitOut : Fits w (outBuf + Δ + 8))
    (hdisj : outBuf + Δ ≤ addr ∨ addr + adjListWords w Δ n ≤ outBuf)
    (hlayout : AdjListAt addr w Δ G x.mem)
    (hbase : x.regs ALReg.base = addr) (hu : x.regs ALReg.rU = u.val)
    (houtBuf : x.regs ALReg.rV = outBuf) :
    ∃ y, ExecWithin w adjListNeighborCode x y (30 * G.degree u + 50) ∧
      y.regs ALReg.out = G.degree u ∧
      (∀ k₁ k₂, k₁ < k₂ → k₂ < G.degree u → y.mem (outBuf + k₁) < y.mem (outBuf + k₂)) ∧
      (∀ v : Fin n, (∃ k < G.degree u, y.mem (outBuf + k) = v.val) ↔ G.Adj u v) ∧
      (∀ a, a < outBuf ∨ outBuf + Δ ≤ a → y.mem a = x.mem a) := by
  obtain ⟨hw2, hΔ1, hbwD, hbwV, hfitTot, hfitTbl, hfitDeg, hfitΔ, _⟩ := hfits
  have ⟨_, hmΔ, hmBwD, hmBwV, hmDegB, hmTblB, hDegAt, _⟩ := hlayout
  have hlenD : (adjListDegBits G Δ).length = n * bitWidth (Δ + 1) := by simp [adjListDegBits]
  have hlenT : (adjListTblBits G Δ).length = n * Δ * bitWidth n := by simp [adjListTblBits]
  have hfit_le : ∀ z, z ≤ addr + adjListWords w Δ n + 16 → Fits w z := fun z hz ↦
    lt_of_le_of_lt hz hfitTot
  have hf1 : Fits w 1 := hfit_le 1 (by omega)
  have hf2 : Fits w 2 := hfit_le 2 (by omega)
  have hf3 : Fits w 3 := hfit_le 3 (by omega)
  have hf4 : Fits w 4 := hfit_le 4 (by omega)
  have hf5 : Fits w 5 := hfit_le 5 (by omega)
  have hfa1 : Fits w (addr + 1) := hfit_le _ (by omega)
  have hfa2 : Fits w (addr + 2) := hfit_le _ (by omega)
  have hfa3 : Fits w (addr + 3) := hfit_le _ (by omega)
  have hfa4 : Fits w (addr + 4) := hfit_le _ (by omega)
  have hfa5 : Fits w (addr + 5) := hfit_le _ (by omega)
  have huBwD_le : u.val * bitWidth (Δ + 1) + bitWidth (Δ + 1) ≤ n * bitWidth (Δ + 1) := by
    have h1 : (u.val + 1) * bitWidth (Δ + 1) ≤ n * bitWidth (Δ + 1) :=
      Nat.mul_le_mul_right _ u.isLt
    have h2 : (u.val + 1) * bitWidth (Δ + 1) = u.val * bitWidth (Δ + 1) + bitWidth (Δ + 1) := by
      ring
    omega
  have hfUBwD : Fits w (u.val * bitWidth (Δ + 1)) := lt_of_le_of_lt (by omega) hfitDeg
  have hfUD : Fits w (u.val * Δ) := by
    have h1 : u.val * Δ ≤ n * Δ * bitWidth n :=
      le_trans (Nat.mul_le_mul_right Δ u.isLt.le) (Nat.le_mul_of_pos_right _ (one_le_bitWidth n))
    exact lt_of_le_of_lt (by omega) hfitTbl
  have hf0 : Fits w 0 := Nat.two_pow_pos w
  unfold adjListNeighborCode
  set body : Code .standard 26 := open ALReg in
    (ram[t1 ← rRow + rI; rbBase ← rTblB; rbPos ← t1 * rBwV; rbLen ← rBwV]).seq <|
    (readBitsCode.rename rbMap).seq <|
    (ram[t1 ← rV + rI; *t1 ← rbOut; rI ← rI + rOne])
  have hp1 : ∃ u1, ExecWithin w (open ALReg in (ram[rOne ← #1;
      t1 ← base + rOne; rD ← *t1;
      t1 ← #2; t1 ← base + t1; rBwD ← *t1;
      t1 ← #3; t1 ← base + t1; rBwV ← *t1;
      t1 ← #4; t1 ← base + t1; rDegB ← *t1;
      t1 ← #5; t1 ← base + t1; rTblB ← *t1;
      rbBase ← rDegB; rbPos ← rU * rBwD; rbLen ← rBwD] : Code .standard 26)) x u1 18 ∧
      u1.regs ALReg.rU = u.val ∧ u1.regs ALReg.rV = outBuf ∧ u1.regs ALReg.rD = Δ ∧
      u1.regs ALReg.rBwV = bitWidth n ∧
      u1.regs ALReg.rTblB = addr + 6 + wordCount w (n * bitWidth (Δ + 1)) ∧
      u1.regs ALReg.rOne = 1 ∧
      u1.regs ALReg.rbBase = addr + 6 ∧
      u1.regs ALReg.rbPos = u.val * bitWidth (Δ + 1) ∧
      u1.regs ALReg.rbLen = bitWidth (Δ + 1) ∧ u1.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [hbase, hu, hmΔ, hmBwD, hmBwV, hmDegB, hmTblB, hf1, hf2, hf3, hf4, hf5,
      hfa1, hfa2, hfa3, hfa4, hfa5, hfUBwD]
    wram_simp [hu, houtBuf, hmΔ, hmBwD, hmBwV, hmDegB, hmTblB]
  rcases hp1 with ⟨u1, hu1, h1u, h1ob, h1D, h1bwV, h1tblB, h1o, h1rbb, h1rbp, h1rbl, h1m⟩
  rcases readBitsCode_exec hw2 (one_le_bitWidth (Δ + 1)) hbwD (by rw [hlenD]; exact huBwD_le)
      (h1m ▸ hDegAt) (by rw [hlenD]; exact hfit_le _ (by dsimp [adjListWords]; omega))
      (lt_of_le_of_lt (by omega) hfitDeg) (x := u1.comap ALReg.rbMap) h1rbb h1rbp h1rbl with
    ⟨w1, hw1, hw1o, _, _, _, hw1m⟩
  set u2 := w1.extend ALReg.rbMap u1
  have hu2 : ExecWithin w (readBitsCode.rename ALReg.rbMap) u1 u2 18 :=
    hw1.rename ALReg.rbMap_inj
  have hk1 : ∀ r : Fin 26, r.val < 16 → u2.regs r = u1.regs r :=
    extend_lt (fun _ ↦ by dsimp [ALReg.rbMap]; omega) w1 u1
  have h2o : u2.regs ALReg.rbOut = G.degree u := by
    change Function.extend ALReg.rbMap w1.regs u1.regs (ALReg.rbMap ReadBitsReg.out) = _
    rw [ALReg.rbMap_inj.extend_apply, hw1o, read_adjListDegBits G hΔ u]
  have h2m : u2.mem = x.mem := hw1m.trans h1m
  have hp2 : ∃ s0, ExecWithin w (open ALReg in (ram[
      rDeg ← rbOut; out ← rbOut; rRow ← rU * rD; rI ← #0] : Code .standard 26)) u2 s0 4 ∧
      s0.regs ALReg.rV = outBuf ∧ s0.regs ALReg.rBwV = bitWidth n ∧
      s0.regs ALReg.rTblB = addr + 6 + wordCount w (n * bitWidth (Δ + 1)) ∧
      s0.regs ALReg.rDeg = G.degree u ∧ s0.regs ALReg.out = G.degree u ∧
      s0.regs ALReg.rRow = u.val * Δ ∧ s0.regs ALReg.rI = 0 ∧
      s0.regs ALReg.rOne = 1 ∧ s0.mem = x.mem := by
    refine WP.exists_execWithin ?_
    wram_exec [h2o, (hk1 _ (by decide)).trans h1u, (hk1 _ (by decide)).trans h1D, hf0, hfUD]
    wram_simp [h2o, (hk1 _ (by decide)).trans h1u, (hk1 _ (by decide)).trans h1ob,
      (hk1 _ (by decide)).trans h1D, (hk1 _ (by decide)).trans h1bwV,
      (hk1 _ (by decide)).trans h1tblB, (hk1 _ (by decide)).trans h1o, h2m]
  rcases hp2 with ⟨s0, hs0, h0ob, h0bwV, h0tblB, h0deg, h0out, h0row, h0i, h0o, h0m⟩
  have hloop : ∀ (m i0 : ℕ) (cur : Data 26) (hmi : m + i0 = G.degree u),
      cur.regs ALReg.rV = outBuf → cur.regs ALReg.rBwV = bitWidth n →
      cur.regs ALReg.rTblB = addr + 6 + wordCount w (n * bitWidth (Δ + 1)) →
      cur.regs ALReg.rDeg = G.degree u → cur.regs ALReg.out = G.degree u →
      cur.regs ALReg.rRow = u.val * Δ → cur.regs ALReg.rI = i0 → cur.regs ALReg.rOne = 1 →
      (∀ k (hk : k < i0), cur.mem (outBuf + k) =
        (adjListNbrs G u)[k]'(by rw [adjListNbrs_length]; omega)) →
      (∀ a, a < outBuf ∨ outBuf + Δ ≤ a → cur.mem a = x.mem a) →
      ∃ y, ExecWithin w (.loop (.lt ALReg.rI ALReg.rDeg) body) cur y (m * 30 + 2) ∧
        y.regs ALReg.out = G.degree u ∧
        (∀ k (hk : k < G.degree u), y.mem (outBuf + k) =
          (adjListNbrs G u)[k]'(by rw [adjListNbrs_length]; omega)) ∧
        (∀ a, a < outBuf ∨ outBuf + Δ ≤ a → y.mem a = x.mem a) := by
    intro m
    induction m with
    | zero =>
      intro i0 cur hmi _ _ _ hcdeg hcout _ hci _ hpref hout
      have hexit := ExecWithin.loop_exit (w := w) (cond := .lt ALReg.rI ALReg.rDeg) (body := body)
        (by change ¬ cur.regs _ < cur.regs _; rw [hci, hcdeg]; omega)
      exact ⟨cur, hexit.mono (by omega), hcout, fun k hk ↦ hpref k (by omega), hout⟩
    | succ m ih =>
      intro i0 cur hmi hcob hcbwV hctblB hcdeg hcout hcrow hci hco hpref hout
      have hi0_lt : i0 < G.degree u := by omega
      have hi0_Δ : i0 < Δ := lt_of_lt_of_le hi0_lt (hΔ u)
      have hidx_lt : u.val * Δ + i0 < n * Δ := by
        have h1 : (u.val + 1) * Δ ≤ n * Δ := Nat.mul_le_mul_right Δ u.isLt
        have h2 : (u.val + 1) * Δ = u.val * Δ + Δ := by ring
        omega
      have hpos_le : (u.val * Δ + i0) * bitWidth n + bitWidth n ≤ n * Δ * bitWidth n := by
        have h1 : (u.val * Δ + i0 + 1) * bitWidth n ≤ n * Δ * bitWidth n :=
          Nat.mul_le_mul_right _ hidx_lt
        have h2 : (u.val * Δ + i0 + 1) * bitWidth n =
            (u.val * Δ + i0) * bitWidth n + bitWidth n := by ring
        omega
      have hfIdx : Fits w (u.val * Δ + i0) := by
        have h1 : u.val * Δ + i0 ≤ n * Δ * bitWidth n :=
          le_trans hidx_lt.le (Nat.le_mul_of_pos_right _ (one_le_bitWidth n))
        exact lt_of_le_of_lt (by omega) hfitTbl
      have hfPos : Fits w ((u.val * Δ + i0) * bitWidth n) := lt_of_le_of_lt (by omega) hfitTbl
      have hfOutI : Fits w (outBuf + i0) := lt_of_le_of_lt (by omega) hfitOut
      have hfI1 : Fits w (i0 + 1) := lt_of_le_of_lt (by omega) hfitΔ
      have hcurAt : AdjListAt addr w Δ G cur.mem :=
        adjListAt_of_eq_on hlayout fun a ha1 ha2 ↦ hout a (by rcases hdisj with h | h <;> omega)
      have hsp1 : ∃ z1, ExecWithin w (open ALReg in (ram[
          t1 ← rRow + rI; rbBase ← rTblB; rbPos ← t1 * rBwV; rbLen ← rBwV] : Code .standard 26))
          cur z1 4 ∧ z1.regs ALReg.rV = outBuf ∧ z1.regs ALReg.rBwV = bitWidth n ∧
          z1.regs ALReg.rTblB = addr + 6 + wordCount w (n * bitWidth (Δ + 1)) ∧
          z1.regs ALReg.rDeg = G.degree u ∧ z1.regs ALReg.out = G.degree u ∧
          z1.regs ALReg.rRow = u.val * Δ ∧ z1.regs ALReg.rI = i0 ∧ z1.regs ALReg.rOne = 1 ∧
          z1.regs ALReg.rbBase = addr + 6 + wordCount w (n * bitWidth (Δ + 1)) ∧
          z1.regs ALReg.rbPos = (u.val * Δ + i0) * bitWidth n ∧
          z1.regs ALReg.rbLen = bitWidth n ∧ z1.mem = cur.mem := by
        refine WP.exists_execWithin ?_
        wram_exec [hcrow, hci, hctblB, hcbwV, hfIdx, hfPos]
        wram_simp [hcob, hcbwV, hctblB, hcdeg, hcout, hcrow, hci, hco]
      rcases hsp1 with ⟨z1, hz1, h1ob', h1bwV', h1tblB', h1deg', h1out', h1row', h1i', h1o',
        h1rbb', h1rbp', h1rbl', h1m'⟩
      rcases readBitsCode_exec hw2 (one_le_bitWidth n) hbwV (by rw [hlenT]; exact hpos_le)
          (h1m' ▸ hcurAt.2.2.2.2.2.2.2)
          (by rw [hlenT]; exact hfit_le _ (by dsimp [adjListWords]; omega))
          (lt_of_le_of_lt (by omega) hfitTbl) (x := z1.comap ALReg.rbMap) h1rbb' h1rbp' h1rbl' with
        ⟨w2, hw2', hw2o, _, _, _, hw2m⟩
      set z2 := w2.extend ALReg.rbMap z1
      have hz2 : ExecWithin w (readBitsCode.rename ALReg.rbMap) z1 z2 18 :=
        hw2'.rename ALReg.rbMap_inj
      have hk2 : ∀ r : Fin 26, r.val < 16 → z2.regs r = z1.regs r :=
        extend_lt (fun _ ↦ by dsimp [ALReg.rbMap]; omega) w2 z1
      have h2o' : z2.regs ALReg.rbOut =
          (adjListNbrs G u)[i0]'(by rw [adjListNbrs_length]; exact hi0_lt) := by
        change Function.extend ALReg.rbMap w2.regs z1.regs (ALReg.rbMap ReadBitsReg.out) = _
        rw [ALReg.rbMap_inj.extend_apply, hw2o, read_adjListTblBits G hΔ1 u hi0_lt hi0_Δ]
      have h2m' : z2.mem = cur.mem := hw2m.trans h1m'
      have hst : ∃ nxt, ExecWithin w (open ALReg in (ram[
          t1 ← rV + rI; *t1 ← rbOut; rI ← rI + rOne] : Code .standard 26)) z2 nxt 3 ∧
          nxt.regs ALReg.rV = outBuf ∧ nxt.regs ALReg.rBwV = bitWidth n ∧
          nxt.regs ALReg.rTblB = addr + 6 + wordCount w (n * bitWidth (Δ + 1)) ∧
          nxt.regs ALReg.rDeg = G.degree u ∧ nxt.regs ALReg.out = G.degree u ∧
          nxt.regs ALReg.rRow = u.val * Δ ∧ nxt.regs ALReg.rI = i0 + 1 ∧
          nxt.regs ALReg.rOne = 1 ∧
          nxt.mem = Function.update cur.mem (outBuf + i0)
            ((adjListNbrs G u)[i0]'(by rw [adjListNbrs_length]; exact hi0_lt)) := by
        refine WP.exists_execWithin ?_
        wram_exec [(hk2 _ (by decide)).trans h1ob', (hk2 _ (by decide)).trans h1i', h2o',
          (hk2 _ (by decide)).trans h1o', hfOutI, hfI1]
        wram_simp [(hk2 _ (by decide)).trans h1ob', (hk2 _ (by decide)).trans h1bwV',
          (hk2 _ (by decide)).trans h1tblB', (hk2 _ (by decide)).trans h1deg',
          (hk2 _ (by decide)).trans h1out', (hk2 _ (by decide)).trans h1row',
          (hk2 _ (by decide)).trans h1i', (hk2 _ (by decide)).trans h1o', h2o', h2m']
      rcases hst with ⟨nxt, hnxt, hnob, hnbwV, hntblB, hndeg, hnout, hnrow, hni, hno, hnm⟩
      have hpref' : ∀ k (hk : k < i0 + 1), nxt.mem (outBuf + k) =
          (adjListNbrs G u)[k]'(by rw [adjListNbrs_length]; omega) := by
        intro k hk; rw [hnm]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · rw [Function.update_of_ne (by omega)]; exact hpref k hlt
        · rw [Function.update_self]
      have hout' : ∀ a, a < outBuf ∨ outBuf + Δ ≤ a → nxt.mem a = x.mem a := by
        intro a ha; rw [hnm, Function.update_of_ne (by omega)]; exact hout a ha
      rcases ih (i0 + 1) nxt (by omega) hnob hnbwV hntblB hndeg hnout hnrow hni hno
          hpref' hout' with ⟨y, hy, hyo, hypref, hyout⟩
      have hiter := ExecWithin.loop_iter
        (by change cur.regs _ < cur.regs _; rw [hci, hcdeg]; omega)
        (hz1.seq (hz2.seq hnxt)) hy
      exact ⟨y, hiter.mono (by omega), hyo, hypref, hyout⟩
  rcases hloop (G.degree u) 0 s0 (by omega) h0ob h0bwV h0tblB h0deg h0out h0row h0i h0o
      (fun _ hk ↦ by omega) (fun _ _ ↦ by rw [h0m]) with ⟨y, hy, hyo, hypref, hyout⟩
  refine ⟨y, ((hu1.seq (hu2.seq hs0)).seq hy).mono (by omega), hyo, ?_, ?_, hyout⟩
  · intro k₁ k₂ h12 h2
    rw [hypref k₁ (lt_trans h12 h2), hypref k₂ h2]
    exact adjListNbrs_strictMono G u (by rw [adjListNbrs_length]; omega)
      (by rw [adjListNbrs_length]; omega) h12
  · intro v
    rw [← adjListNbrs_mem_iff G u v, List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, hkv⟩
      refine ⟨k, by rw [adjListNbrs_length]; exact hk, ?_⟩
      rw [← hypref k hk]; exact hkv
    · rintro ⟨k, hk, hkv⟩
      rw [adjListNbrs_length] at hk
      exact ⟨k, hk, (hypref k hk).trans hkv⟩

/-- **Corollary 12 Part 2 — Space for ALL `Δ ≥ 1` (Even and Odd)**:
For ANY `Δ : ℕ → ℕ` with `∀ n, 1 ≤ Δ n` and machine word size `1 ≤ w n ≤ Cw * (Nat.log 2 n + 1)`,
the bit-packed adjacency-list structure `AdjListAt` occupies at most
`n * Δ n * log₂ n + o(n * Δ n * log₂ n)` bits. -/
theorem cor_bounded_degree_all_delta_space {Δ w : ℕ → ℕ} {Cw : ℕ}
    (hΔ : ∀ n, 1 ≤ Δ n) (hw1 : ∀ n, 1 ≤ w n) (hwU : ∀ n, w n ≤ Cw * (Nat.log 2 n + 1)) :
    ∃ g : ℕ → ℝ,
      g =o[atTop] (fun n : ℕ ↦ (n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ)) ∧
      ∀ᶠ n in atTop,
        ((w n * adjListWords (w n) (Δ n) n : ℕ) : ℝ) ≤
          (n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ) + g n := by
  let g : ℕ → ℝ := fun n ↦
    max 0 (((w n * adjListWords (w n) (Δ n) n : ℕ) : ℝ) -
      (n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ))
  refine ⟨g, ?_, Filter.Eventually.of_forall fun n ↦ by
    dsimp only [g]; linarith [le_max_right (0 : ℝ)
      (((w n * adjListWords (w n) (Δ n) n : ℕ) : ℝ) -
        (n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ))]⟩
  rw [isLittleO_iff]
  intro ε hε
  have hln_ev : ∀ᶠ n : ℕ in atTop, max 4 (16 / ε) ≤ Real.logb 2 (n : ℝ) :=
    ((Real.tendsto_logb_atTop (by norm_num)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨M, hM⟩ := exists_nat_gt ((32 * (Cw : ℝ) + 32) / ε)
  filter_upwards [hln_ev, eventually_ge_atTop (max 4 (M + 1))] with n hln hn
  have hn4 : 4 ≤ n := le_trans (le_max_left 4 _) hn
  have hMle : (32 * (Cw : ℝ) + 32) / ε ≤ (n : ℝ) := by
    have : M + 1 ≤ n := le_trans (le_max_right 4 _) hn
    have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : M ≤ n)
    linarith
  have hln4 : 4 ≤ Real.logb 2 (n : ℝ) := le_trans (le_max_left 4 _) hln
  have hlnE : 16 / ε ≤ Real.logb 2 (n : ℝ) := le_trans (le_max_right 4 _) hln
  have hΔ1 : 1 ≤ Δ n := hΔ n
  have hw_words : w n * adjListWords (w n) (Δ n) n ≤
      n * Δ n * bitWidth n + n * bitWidth (Δ n + 1) + 8 * w n := by
    have h1 : wordCount (w n) (n * bitWidth (Δ n + 1)) * w n ≤ n * bitWidth (Δ n + 1) + w n :=
      wordCount_mul_le (hw1 n)
    have h2 : wordCount (w n) (n * Δ n * bitWidth n) * w n ≤ n * Δ n * bitWidth n + w n :=
      wordCount_mul_le (hw1 n)
    dsimp only [adjListWords]
    have hmul : w n * (6 + wordCount (w n) (n * bitWidth (Δ n + 1)) +
        wordCount (w n) (n * Δ n * bitWidth n)) =
        6 * w n + wordCount (w n) (n * bitWidth (Δ n + 1)) * w n +
        wordCount (w n) (n * Δ n * bitWidth n) * w n := by ring
    omega
  have hbwΔ : bitWidth (Δ n + 1) ≤ 3 * Δ n := by
    rw [bitWidth_eq]
    have hlog : Nat.log 2 (Δ n + 1) ≤ Δ n + 1 := Nat.log_le_self 2 (Δ n + 1)
    omega
  have hbwN : (bitWidth n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
    rw [bitWidth_eq, Nat.cast_add, Nat.cast_one]
    have h1 : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hp : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hp
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
    linarith
  have hwR : (w n : ℝ) ≤ 2 * (Cw : ℝ) * Real.logb 2 (n : ℝ) := by
    have h1 : (w n : ℝ) ≤ (Cw : ℝ) * ((Nat.log 2 n : ℝ) + 1) := by exact_mod_cast hwU n
    have hlog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hp : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hp
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
    have h2 : (Nat.log 2 n : ℝ) + 1 ≤ 2 * Real.logb 2 (n : ℝ) := by linarith
    have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg Cw)
    linarith
  have htotR : ((w n * adjListWords (w n) (Δ n) n : ℕ) : ℝ) ≤
      (n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ) +
      4 * (n : ℝ) * (Δ n : ℝ) + 16 * (Cw : ℝ) * Real.logb 2 (n : ℝ) := by
    have hcast : ((w n * adjListWords (w n) (Δ n) n : ℕ) : ℝ) ≤
        (n : ℝ) * (Δ n : ℝ) * (bitWidth n : ℝ) +
        (n : ℝ) * (bitWidth (Δ n + 1) : ℝ) + 8 * (w n : ℝ) := by exact_mod_cast hw_words
    have h1 : (n : ℝ) * (Δ n : ℝ) * (bitWidth n : ℝ) ≤
        (n : ℝ) * (Δ n : ℝ) * (Real.logb 2 (n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hbwN (by positivity)
    have h2 : (n : ℝ) * (bitWidth (Δ n + 1) : ℝ) ≤ 3 * (n : ℝ) * (Δ n : ℝ) := by
      have : (bitWidth (Δ n + 1) : ℝ) ≤ 3 * (Δ n : ℝ) := by exact_mod_cast hbwΔ
      nlinarith
    linarith
  have htail1 : 4 * (n : ℝ) * (Δ n : ℝ) ≤
      (ε / 2) * ((n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have h1 : 16 ≤ Real.logb 2 (n : ℝ) * ε := (div_le_iff₀ hε).mp hlnE
    have h2 : 4 ≤ (ε / 2) * Real.logb 2 (n : ℝ) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (n : ℝ) * (Δ n : ℝ))
    linarith [show (n : ℝ) * (Δ n : ℝ) * ((ε / 2) * Real.logb 2 (n : ℝ)) =
      (ε / 2) * ((n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ)) by ring]
  have htail2 : 16 * (Cw : ℝ) * Real.logb 2 (n : ℝ) ≤
      (ε / 2) * ((n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ)) := by
    have h1 : 32 * (Cw : ℝ) + 32 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hMle
    have hΔR : (1 : ℝ) ≤ (Δ n : ℝ) := by exact_mod_cast hΔ1
    have h2 : 16 * (Cw : ℝ) ≤ (ε / 2) * ((n : ℝ) * (Δ n : ℝ)) := by
      have : (n : ℝ) ≤ (n : ℝ) * (Δ n : ℝ) := le_mul_of_one_le_right (by positivity) hΔR
      have : (ε / 2) * (n : ℝ) ≤ (ε / 2) * ((n : ℝ) * (Δ n : ℝ)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ Real.logb 2 (n : ℝ))
    linarith [show (ε / 2) * ((n : ℝ) * (Δ n : ℝ)) * Real.logb 2 (n : ℝ) =
      (ε / 2) * ((n : ℝ) * (Δ n : ℝ) * Real.logb 2 (n : ℝ)) by ring]
  rw [Real.norm_of_nonneg (le_max_left 0 _), Real.norm_of_nonneg (by positivity)]
  apply max_le (by positivity)
  linarith

end Papers.arxiv_2311_02427
